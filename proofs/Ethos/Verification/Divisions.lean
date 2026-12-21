import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.PNat.Notation
import Mathlib.Tactic.DeriveFintype

/-!
# Aristotle's divisions, checked by enumeration

The witness for the crate `ethica`: two hundred and twenty-eight divisions in which Aristotle derives
the species from differentiae (predicables, constitutions, kinds of rhetoric,
the three dispositions of a character triad, voluntariness, harms in
associations, friendship species, friendship conditions, the five intellectual
states, particular justice, transactions, the three right household
associations, the VII.1 avoidable/choiceworthy character scale, the four
self-control states, the pleasure/pain endurance quartet, the two species
of acrasia, soul parts, virtue genera, completeness of ends, the three kinds
of goods, the three prominent lives, activity vs motion, primary vs secondary
happiness, participation in contemplation, the three soul occurrences, the
two kinds of mean, mean-receptive vs intrinsically bad actions, political
justice, enacted just/unjust acts, law/equity/decree, the five kinds of
practical wisdom, imperative vs discerning practical faculties, utility
friendship exchanges, shared belief vs practical agreement vs concord vs
faction, the four kinds of desire, choice vs opinion, the objects of
deliberation, true courage and its five likenesses, the two forms of citizen
courage, unqualified vs qualified acrasia, the three genera of desires and
pleasures, the two kinds of self-love, natural vs non-natural pleasures,
human vs brutish vs morbid acrasia, anger vs appetite acrasia, craft vs virtue
criteria, the three conditions of virtuous action, becoming good by nature,
habit, or teaching, paternal command vs public law, cleverness vs practical
wisdom, natural vs proper ethical virtue, general vs particular justice,
political vs household-likeness justice, proper vs alien pleasures, ethical
quality of proper pleasures, praiseworthy vs prized goods vs capacities,
soul vs bodily pleasures, the five senses in temperance, common vs
peculiar appetites, giving vs taking wealth, proper prodigality vs illiberality,
the two separable parts of illiberality, shame across youth vs older age,
shame vs virtue, the four kinds of irascible excess, the three kinds of boaster, the two kinds
of self-deprecation, friendship self-error vs deception, friendship dissolution
grounds, goodwill vs fondness vs friendship, simple vs proportional
reciprocity, suffering unjust things vs suffering injustice, unjust distributor
vs recipient, the three classes receptive of unqualified goods and justice,
liberality vs magnificence, possession vs work excellence, the four
self-estimation states around magnanimity, pusillanimity vs vanity, the unnamed
social mean vs friendship, obsequious vs flatterer, old vs new comedy, the
three social means, equality order in justice vs friendship, loving vs being
loved, partial vs political communities, benefactors vs recipients, sources of
happiness, strokes of fortune, kinship/comrade/compact friendships, kinship
relations, unstipulated repayment measures, conflicting-obligation rulings,
number of friends by kind, need for friends in misfortune vs good fortune,
attending friends' good fortune, kinds of fearful things, superhuman vs
human-scale terrors, the four states around fear and confidence, opinions about
pleasure, modes of opposition between pleasure and pain, necessary vs per-se
activities, virtuous actions vs pleasant amusements, activity vs product ends,
architectonic vs subordinate sciences, known-to-us vs known-unqualifiedly,
per-se vs instrumental goods, the three objects of choice, true vs apparent
good of wish, intemperance vs cowardice on voluntariness, good deliberation
vs science/guesswork/opinion, unqualified vs particular good deliberation,
modes of having and using knowledge in acrasia, the three VII.11
objections against pleasure, suffering vs doing injustice, unequal friendship
shares, living-together friendships of the base vs decent, voluntary control
over actions vs states, confidence vs fear as courage's sphere, courage's
pleasant end vs painful surroundings, the unnamed small-honour virtue vs
magnanimity, self-relation of the decent vs base, the blessed person's need for
friends by kind, human vs herd living together, friendship vs justice as the
bond of the polis, primary vs likeness friendship, active vs dispositional
friendship, fondness as passion vs friendship as state, pleasure vs utility as secondary
friendships, individual vs polis good, listener of politics by passion vs
reason, friends' fortunes around the living vs the dead, excess/deficiency vs
proportionate activity measure, steering from the worse extreme on the
second-best tack, merely true vs determined right-reason account, the three
VII.2 cognitive aporiai on acrasia, the acratic vs wicked city-and-laws
contrast, habituated vs natural acrasia curability, seeming bad pleasures,
replenishing vs settled pleasure states, unqualified vs impeding pain,
happiness vs good fortune, natural vs incidental remedial pleasure,
composite vs simple pleased nature, syllogism kinds, uses of dialectic,
sameness kinds, numerical sameness renderings, category signification,
dialectical problem aims, thesis kinds, induction vs syllogism, the four
dialectical tools, ethical/physical/logical propositions, philosophical vs
dialectical treatment, difference inquiry, likeness inquiry, stochastic faculty
completion, universal vs per-genus method, excluded non-dialectical items,
dialectical proposition sources, synonymy vs homonymy, contrary disagreement
modes, same-name genera subordination, non-necessary dialectical premises,
direct vs reductio reasoning, causes of hard-to-argue problems, questioner vs
answerer tasks, discourse aims, thesis standing, the six answerer rules,
responses to unclear/ambiguous questions, syllogistic premise roles,
disreputable hypothesis modes, objection kinds, argument kinds (philosopheme,
epicheirema, sophism, aporema), false argument modes, begging-the-question
modes, begging vs contraries error sites, the dialectician's two tasks,
consequences of numerical unity for greatest things, taxonomic divergence
against sameness, destructive vs constructive sameness topoi for definitions,
the three admissible contrary-definition combinations, definition comparisons
from the more/similar, ready-at-hand definition topoi, universal vs particular
accident problems, two-way vs one-way refutation across predicables,
unqualified vs relative science choiceworthiness, per-se vs incidental causes of
good/evil, prior vs posterior consequences, superfluity vs necessity, intrinsic
vs reputation choiceworthiness, comparative vs unqualified choiceworthy proofs,
addition vs subtraction degree tests, particular comparison force from
more/similar/less, the 1/2/3/4 refutation ladder of particular theses,
genus-species extension, first-division vs sub-species participation, two-genera
subordination, establishing a genus via a higher genus, the six taxonomic
misplacements of genus/species/differentia, proper vs metaphorical genus
predication, negative vs subject intermediates, the three contrary-genus
establishment modes, privation genus topoi, the three relative-inherence
modalities, state/activity confusion, choiceworthiness relative to capacity as
genus, in-subject vs said-of-subject predication, more-and-less genus inquiry,
and the three criteria separating genus from differentia, the four kinds of
property, 2 vs 4 relative-property problems, the two modes of not-more-known
property rendering, the two repetition modes, self-use vs posterior-use in
property rendering, perceptible property soundness, subject vs in-subject
property order, temporal coincidence of property and subject, homoeomerous
whole-and-part properties, the three affirmation/negation property topoi,
similarly- vs alike-related property topoi, being/becoming/perishing transfer,
the four more-and-less property topoi, the three similarly-belonging property
topoi, similarly-related vs similarly-belonging basis, potentiality properties
toward being/non-being, and superlative properties), what
establishing each predicable requires, the II.7-8 / IV.1-8 / V.5 table of
character states, the ten category genera of Τοπ. Α.9, the ten property
qualifications of Τοπ. Ε.5, and the nine household
likenesses of Θ.10-11.
The tables `predicable`, `constitution`, `rhetoric`, `disposition`,
`voluntary`, `harm`, `friendship`, `relation`, `intellectual`,
`particularJustice`, `transaction`, `householdFriendship`, `avoidableCharacter`,
`selfControl`, `endurance`, `acrasiaSpecies`, `soulPart`, `virtueGenus`,
`endKind`, `goodKind`, `lifeKind`, `activityKind`, `happinessKind`,
`contemplationSharer`, `soulOccurrence`, `meanKind`, `meanReceptivity`,
`politicalJustice`, `justDeed`, `lawMeasure`, `phronesisKind`,
`practicalFaculty`, `utilityFriendship`, `agreementKind`, `desireKind`,
`choiceOrOpinion`, `deliberationObject`, `courageMode`, `citizenCourage`,
`acrasiaQualification`, `pleasureGenus`, `selfLoveKind`, `naturalPleasure`,
`acrasiaRank`, `spiritOrAppetiteAcrasia`, `craftOrVirtueCriterion`,
`virtueCondition`, `goodnessOrigin`, `commandKind`, `opinativeKind`,
`ethicalVirtueKind`, `justiceScope`, `communityJustice`, `pleasureRelation`,
`pleasureQuality`, `honourRank`, `pleasureSeat`, `sensePleasure`,
`appetiteKind`, `wealthAction`, `wealthVice`, `illiberalityPart`, `shameAge`,
`shameOrVirtue`, `irascibleKind`, `boasterKind`, `ironistKind`,
`friendshipDeception`, `friendshipDissolution`, `goodwillRank`,
`reciprocityKind`, `unjustSuffering`, `distributionParty`,
`justiceSubject`, `wealthVirtue`, `possessionOrWork`, `worthEstimation`,
`magnanimityVice`, `socialOrFriendship`, `excessPleaserKind`, `comedyKind`,
`socialMean`, `equalityOrder`, `lovingSide`, `communityKind`,
`benefactionParty`, `happinessSource`, `fortuneEvent`, `communityFriendship`,
`kinshipRelation`, `repaymentMeasure`, `debtRuling`, `friendNumber`,
`friendNeed`, `goodFortunePresence`, `fearfulKind`, `fearfulScale`,
`fearState`, `pleasureOpinion`, `oppositionMode`, `activityChoice`,
`perSeActivity`, `endMode`, `scienceRank`, `knownKind`, `goodSense`,
`choiceObject`, `wishObject`, `intemperanceOrCowardice`, `eubouliaContrast`,
`eubouliaKind`, `knowledgeMode`, `pleasureObjection`,
`sufferingOrDoingInjustice`, `unequalFriendshipParty`,
`livingTogetherFriendship`, `actionOrState`, `courageSphere`, `courageAspect`,
`honourVirtue`, `selfRelation`, `blessedFriendNeed`, `livingTogetherMode`,
`polisBond`, `friendshipSense`, `friendshipActivity`, `fondnessOrFriendship`,
`lesserFriendship`, `goodScope`, `politicsListener`, `friendsFortune`,
`activityMeasure`, `extremeRank`, `meanAccount`, `acrasiaAporia`,
`acraticOrWicked`, `acrasiaOrigin`, `seemingBadPleasure`, `pleasureState`,
`painBadness`, `happinessOrGoodFortune`, `pleasureMode`, `pleasedNature`,
`syllogismKind`, `dialecticUse`, `samenessKind`, `numericalSamenessRendering`,
`categorySignification`, `problemAim`, `thesisKind`, `dialecticalArgumentKind`,
`dialecticTool`, `propositionPart`, `treatmentMode`, `differenceInquiry`,
`likenessInquiry`, `facultyEnd`, `methodOrder`, `nonDialecticalItem`,
`dialecticalPropositionKind`, `nameCommunity`, `contraryDisagreement`,
`sameNameGenera`, `extraPremiseKind`, `syllogismCourse`, `hardProblemCause`,
`dialogueTask`, `meetingAim`, `thesisStanding`, `answerRule`,
`ambiguityResponse`, `syllogisticPremiseRole`, `disreputableHypothesis`,
`objectionKind`, `argumentKind`, `falseArgumentMode`, `beggingQuestionMode`,
`beggingError`, `dialecticTask`, `greatestConsequence`, `samenessDivergence`,
`samenessTopos`, `contraryDefinition`, `definitionComparison`, `readyToposKind`,
`accidentProblem`, `refutationWays`, `scienceChoiceworthy`, `goodCause`,
`consequenceInquiry`, `superfluityOrNecessity`, `choiceSource`,
`choiceworthyProof`, `degreeCriterion`, `particularComparison`,
`particularThesis`, `genusExtension`, `genusParticipant`, `twoGeneraRelation`,
`genusEstablishmentCondition`, `taxonomicMisplacement`, `genusPredicationMode`,
`intermediateMode`, `contraryGenusEstablishment`, `privationGenusTopos`,
`relativeInherenceMode`, `stateActivityConfusion`, `capacityChoiceworthiness`,
`subjectPredication`, `genusMoreAndLess`, `genusDifferentiaCriterion`,
`propertyKind`, `relativePropertyProblem`, `notMoreKnownMode`,
`repetitionMode`, `selfUseProperty`, `perceptibleProperty`,
`propertySubjectOrder`, `propertyTemporalOrder`, `homoeomerousProperty`,
`affirmationNegationTopos`, `similarlyOrAlikeRelated`,
`beingBecomingPerishing`, `moreAndLessPropertyTopos`,
`similarlyBelongingTopos`, `similarlyRelatedVsBelonging`, `potentialProperty`,
and `superlativeProperty` map differentiae to species,
one row per species in the order of the Rust `ΕΙΔΗ`; `deviation`, `better`,
`worse`, `time`, `end` and `requirements` map each species, in that order, to
its deviation, rank, time, end or requirements; `byNumber` and `byWealth` list
the four cases in `sovereigns` order, the order of the Rust `ΚΥΡΙΟΙ`;
`extremeOpposite`, `disposition`, `positionPraiseworthy`, `namingHasLabel`,
`namingHasAristotelianName`, `moreOpposed`, `hasUnnamedExcess`, `stateNaming`,
`statePosition` and `inNamedCatalogue` mirror `ethica`'s `διαγραφή` tables and
predicates; `voluntary`, `voluntaryAtTime`, `voluntaryUnqualified`,
`involuntary`, `originInternal`, `harm`, `harmIsUnjustAct`, `harmMarksUnjust`,
and `voluntaryHarm` mirror `ethica`'s `ἑκούσιον` tables, predicates, and
voluntary-harm classifier; `lovableAsEnd`, `friendship`, `friendshipPerSe`,
`friendshipIncidental`, `friendshipEnduring`, `friendshipHasLovable`,
`relation`, and `relationIsFriendship` mirror `ethica`'s `φιλία` tables and
predicates; `intellectual`, `intellectualPart`, `intellectualContingent`,
`intellectualDemonstrative`, `intellectualOfFirstPrinciples`, and
`intellectualVirtueOfPart` mirror `ethica`'s `διάνοια` tables and predicates;
`particularJustice`, `justiceProportion`, `justiceByWorth`, `transaction`,
and `transactionVoluntary` mirror `ethica`'s `δικαιοσύνη` tables and
predicates; `householdFriendship`, `householdEquality`,
`householdToLikeness`, `likenessConstitution`, `likenessRightInHousehold`, and
`likenessFriendship` mirror `ethica`'s `οἰκία` tables and predicates;
`avoidableCharacter`, `avoidableHuman`, `choiceworthyHuman`, `selfControl`,
`selfControlPreservesPrinciple`, `selfControlHasBadAppetites`,
`selfControlActsByReason`, `selfControlActsByChoice`, `endurance`,
`enduranceOpposite`, `acrasiaSpecies`, and `acrasiaBetter` mirror `ethica`'s
`ἐγκράτεια` tables and predicates; `soulPart`, `soulPartIrrational`,
`soulPartSharesReason`, `soulPartVirtueGenus`, `virtueGenus`,
`virtueGenusPart`, `endKind`, `endChosenForSelf`, `endChosenForOther`,
`endCompleteUnqualified`, `endMoreComplete`, `goodKind`, `goodKindChief`, and
`lifeKind` mirror `ethica`'s `ψυχή` tables and predicates; `activityKind`,
`activityWholeInNow`, `activityHasSpeed`, `activityIncompleteInParts`,
`happinessKind`, `happinessVirtue`, `happinessLife`, `happinessNeedsEquipment`,
`happinessBetter`, `contemplationSharer`, `contemplationSharerShares`, and
`contemplationSharerHappy` mirror `ethica`'s `ἐνέργεια` tables and predicates;
and `soulOccurrence`, `soulOccurrencePraisedOrBlamed`, `soulOccurrenceMoved`,
`soulOccurrenceByNature`, `soulOccurrenceVirtueGenus`, `meanKind`,
`meanSameForAll`, `meanOfVirtue`, `meanProportion`, `meanReceptivity`,
`meanReceptivityAdmitsMean`, and `meanReceptivityAlwaysErred` mirror `ethica`'s
`ἕξις` tables and predicates; and `politicalJustice`,
`politicalJusticeSameEverywhere`, `politicalJusticeMutableHere`, `justDeed`,
`justDeedIsJust`, `justDeedEnactedVoluntarily`, `justDeedFromVoluntary`,
`lawMeasure`, `lawMeasureUniversal`, `lawMeasureRectifiesLaw`, and
`lawMeasureBetterThanLegal` mirror `ethica`'s `νόμος` tables and predicates;
and `phronesisKind`, `phronesisKindState`, `phronesisKindAboutPolis`,
`phronesisKindArchitectonic`, `phronesisKindParticularPolitical`,
`practicalFaculty`, `practicalFacultyImperative`,
`practicalFacultyCriticalOnly`, and `practicalFacultyOfUltimates` mirror
`ethica`'s Ζ.8 and Ζ.10-11 `διάνοια` tables and predicates; and
`utilityFriendship`, `utilityFriendshipKind`, `utilityFriendshipLegal`,
`utilityFriendshipOnStatedTerms`, `utilityFriendshipHasDeferral`,
`agreementKind`, `agreementAboutPractical`, `agreementInSameSubject`,
`agreementSharedChoiceAndAction`, and `agreementPoliticalFriendship` mirror
`ethica`'s Θ.13 and Ι.6 `φιλία` tables and predicates; and `desireKind`,
`desireSharedWithNonRational`, `desireDeliberative`, `desireAdmitsImpossible`,
`choiceOrOpinion`, `choiceOrOpinionDividedByTruth`,
`choiceOrOpinionShapesCharacter`, `deliberationObject`,
`deliberationObjectDeliberable`, and `deliberationObjectOfPerception` mirror
`ethica`'s `βούλευσις` tables and predicates; and `courageMode`,
`courageModeProper`, `courageModeMostLike`, `courageModeMostNatural`,
`citizenCourage`, `citizenCourageByShame`, `citizenCourageMostLike`, and
`citizenCourageBetter` mirror `ethica`'s `ἀνδρεία` tables and predicates; and
`acrasiaQualification`, `acrasiaUnqualified`, `acrasiaByLikeness`,
`acrasiaSameAsTemperance`, `acrasiaBlamedAsVice`, `pleasureGenus`,
`pleasureGenusNoble`, and `pleasureGenusNotBlamedForDesiring` mirror `ethica`'s
Η.4 `ἐγκράτεια` tables and predicates; and `selfLoveKind`,
`selfLoveGratifiesPart`, `selfLoveReproached`, `selfLovePraiseworthy`, and
`selfLoveBenefitsOthers` mirror `ethica`'s Ι.8 `φιλία` tables and predicates;
and `naturalPleasure`, `naturalPleasureIsNatural`,
`naturalPleasureUnqualified`, `acrasiaRank`, `acrasiaRankUnqualified`,
`acrasiaRankByAddition`, `acrasiaRankOutsideVice`, `spiritOrAppetiteAcrasia`,
`spiritOrAppetiteFollowsReason`, `spiritOrAppetitePlotting`, and `spiritOrAppetiteMoreShameful` mirror `ethica`'s
Η.5-6 `ἐγκράτεια` tables and predicates; and `craftOrVirtueCriterion`,
`craftOrVirtueInProduct`, `craftOrVirtueNeedsChoiceAndFirmness`,
`virtueCondition`, `virtueConditionCountedForCraft`,
`virtueConditionFromRepeatedAction`, and `virtuousActionCheck` mirror `ethica`'s
Β.4 `ἕξις` tables, predicates, and virtuous-action classifier; and
`goodnessOrigin`, `goodnessOriginUpToUs`, `goodnessOriginPreworksSoul`,
`goodnessOriginNeedsHabituation`, `commandKind`, `commandKindCoercive`, and
`commandKindKinshipAndBenefits` mirror `ethica`'s Κ.9 `νόμος` tables and
predicates; and `opinativeKind`, `opinativeIsState`, `opinativeWithoutVirtue`,
`opinativeIntellectualState`, `ethicalVirtueKind`,
`ethicalVirtueInChildrenAndBeasts`, `ethicalVirtueWithPracticalWisdom`,
`ethicalVirtueSeparable`, and `ethicalVirtueAnalogue` mirror `ethica`'s Ζ.12-13
`διάνοια` tables and predicates; and `justiceScope`,
`justiceScopeOtherDirected`, `justiceScopeWholeVirtue`,
`justiceScopePartOfWhole`, `justiceScopeContraryPleonexia`,
`communityJustice`, `communityJusticePolitical`,
`communityJusticeByLikeness`, `communityJusticeAsPartOfSelf`, and
`communityJusticeMoreJust` mirror `ethica`'s Ε.1-2 and Ε.6 `δικαιοσύνη` tables
and predicates; `pleasureRelation`, `pleasureRelationIntensifies`,
`pleasureRelationImpedes`, `pleasureRelationLikeProperPain`,
`pleasureQuality`, `pleasureQualityChoiceworthy`, `pleasureQualityAvoidable`,
and `pleasureQualityNeutral` mirror `ethica`'s Κ.5 `ἐνέργεια` tables and
predicates; and `honourRank`, `honourRankPraised`, `honourRankBlessed`,
`honourRankHappiness`, and `honourRankAbovePraise` mirror `ethica`'s Α.12
`ψυχή` tables and predicates; and `pleasureSeat`,
`pleasureSeatAdmitsTemperance`, `sensePleasure`,
`sensePleasureTemperanceSphere`, `sensePleasureSharedWithAnimals`,
`sensePleasurePrimaryIntemperance`, `appetiteKind`, `appetiteKindCommon`,
`appetiteKindErrInOneWay`, and `appetiteKindManyErrManyWays` mirror `ethica`'s
Γ.10-11 `σωφροσύνη` tables and predicates.
Each block between `ethica:begin` and `ethica:end` is laid out so that a Rust
conformance test can regenerate it from the crate and compare it byte for byte.
Every theorem is decided over the finite types, except the general lemmas on
`judge`, on `belongsOver`, on the stated comparisons of friendship, and on the
geometric and arithmetic proportions of Ε.3-4.

The predicables (Τοπ. Α.4, Τοπ. Α.5, Τοπ. Α.8). Every predicate either converts
with its subject or does not: «Ἀνάγκη γὰρ πᾶν τὸ περί τινος κατηγορούμενον ἤτοι
ἀντικατηγορεῖσθαι τοῦ πράγματος ἢ μή» (Τοπ. Α.8; τάξις). A convertible predicate
is a definition if it signifies the essence, else a property: «εἰ μὲν γὰρ
σημαίνει τὸ τί ἦν εἶναι, ὅρος, εἰ δὲ μὴ σημαίνει, ἴδιον» (Τοπ. Α.8). One that
does not convert is or is not among the things said in the subject's
definition: «ἤτοι τῶν ἐν τῷ ὁρισμῷ τοῦ ὑποκειμένου λεγομένων ἐστὶν ἢ οὔ»
(Τοπ. Α.8). The differentia is ranked with the genus: «τὴν διαφορὰν ὡς οὖσαν
γενικὴν ὁμοῦ τῷ γένει τακτέον» (Τοπ. Α.4; τάξις). Hypotheses: the two tests are
Booleans, the second chosen by the first; `genus` covers the differentia;
`judge` takes its premise on the definition from the caller and decides only
over the cases supplied, so a predicate it calls a `property` may belong,
beyond those cases, to something other than the subject. Of a predicate that
may belong to something else the text allows only a qualified property: «οὐχ
ἁπλῶς ἀλλὰ ποτὲ ἢ πρός τι ἴδιον ῥηθήσεται» (Τοπ. Α.5). The two general lemmas
on `judge` state, for this model, the asymmetry of refuting and establishing
(Τοπ. Η.5).

The constitutions (Θ.10 1160a31-b22, Πολ. Γ.7 1279a22-b10, Πολ. Γ.8
1279b11-1280a6). There are three kinds of constitution and as many deviations,
their corruptions: «πολιτείας δʼ ἐστὶν εἴδη τρία, ἴσαι δὲ καὶ παρεκβάσεις, οἷον
φθοραὶ τούτων» (Θ.10 1160a31-32). The Politics supplies the differentiae: one,
few or many are sovereign, for the common advantage or their own (Πολ. Γ.7
1279a27-31), and pairs each correct form with its deviation (Πολ. Γ.7
1279b4-6). The third correct form keeps the Ethics' name, τιμοκρατία (Θ.10
1160a33-35); the Politics calls it πολιτεία (Πολ. Γ.7 1279a37-39). Kingship is
the best correct form and timocracy the worst: «τούτων δὲ βελτίστη μὲν ἡ
βασιλεία, χειρίστη δʼ ἡ τιμοκρατία» (Θ.10 1160a35-36). Tyranny is the worst:
«καὶ φανερώτερον ἐπὶ ταύτης ὅτι χειρίστη» (Θ.10 1160b8-9). Democracy is the
least bad: «ἥκιστα δὲ μοχθηρόν ἐστιν ἡ δημοκρατία» (Θ.10 1160b19-20).
Hypotheses: a ranking is a rank in `Nat`, the number of forms of the same kind
ranked below; the text names the extremes of each triple, and strictness fixes
the middle. The worst is the contrary of the best: «κάκιστον δὲ τὸ ἐναντίον τῷ
βελτίστῳ» (Θ.10 1160b9). The maxim names the extreme case; that the order
reverses over all three is what the two rankings, stated separately, are found
to satisfy (`ranking_reversal`).

The Politics defines oligarchy and democracy by wealth (Πολ. Γ.8 1279b17-19).
Both puzzles turn on the many rich and the few poor (Πολ. Γ.8 1279b20-34), and
the conclusion is that number is accidental (Πολ. Γ.8 1279b34-1280a3).
Hypotheses: the cases are the four pairs of number and wealth, listed in
`sovereigns`; `byNumber` reads the division by sovereign and aim in its
own-advantage column, `byWealth` the definitions by wealth.

Friendship in the deviations. It is slight, as justice is, and least in the
worst: «ἐν δὲ ταῖς παρεκβάσεσιν, ὥσπερ καὶ τὸ δίκαιον ἐπὶ μικρόν ἐστιν, οὕτω
καὶ ἡ φιλία, καὶ ἥκιστα ἐν τῇ χειρίστῃ» (Θ.11 1161a30-32). The worst is
tyranny, where there is no friendship or little: «ἐν τυραννίδι γὰρ οὐδὲν ἢ
μικρὸν φιλίας» (Θ.11 1161a32-33); in the model it is the deviation that
`Deviation.worse` ranks highest. It is more in democracies than in tyrannies:
«ἐπὶ μικρὸν δὴ καὶ ἐν ταῖς τυραννίσιν αἱ φιλίαι καὶ τὸ δίκαιον, ἐν δὲ ταῖς
δημοκρατίαις ἐπὶ πλεῖον» (Θ.11 1161b8-10). In each constitution friendship
reaches as far as justice: «καθʼ ἑκάστην δὲ τῶν πολιτειῶν φιλία φαίνεται, ἐφʼ
ὅσον καὶ τὸ δίκαιον» (Θ.11 1161a10-11). Hypothesis not taken: that the ranking
of the deviations by badness ranks their injustice, which through that bridge
would order friendship in oligarchy against democracy. The model constrains
friendship only by the two stated comparisons, and they leave that pair open
(`friendship_left_open`).

The kinds of rhetoric (Ῥητ. Α.3 1358a36-b29). The hearer is a spectator, or a
judge of things to come or of things done (Ῥητ. Α.3 1358b2-8). Each kind has
its time (Ῥητ. Α.3 1358b13-20) and its end with that end's contrary (Ῥητ. Α.3
1358b20-29). Hypothesis: `Rhetoric.time` is the most proper time; the
epideictic's is the present, though it also recalls the past and conjectures
the future (Ῥητ. Α.3 1358b17-20).

Establishing and refuting (Τοπ. Η.5). Against a definition one point suffices:
«Ἀναιροῦντι μὲν οὖν ἀπόχρη πρὸς ἕνα διαλεγῆναι» (Τοπ. Η.5). Establishing it must
show that what is said belongs, that the genus given is a genus and that the
account is proper: «καὶ γὰρ ὅτι ὑπάρχει τὰ εἰρημένα καὶ ὅτι γένος τὸ ἀποδοθὲν
καὶ ὅτι ἴδιος ὁ λόγος» (Τοπ. Η.5); and besides, that the account signifies the
essence: «ὅτι δηλοὶ τὸ τί ἦν εἶναι ὁ λόγος» (Τοπ. Η.5). A property must be shown
to belong to the subject alone and to convert with it: «ὅτι μονῳ ὑπάρχει καὶ
ἀντικατηγορεῖται τοῦ πράγματος» (Τοπ. Η.5). A genus must be shown not only to
belong but to belong as a genus: «Ἔτι κατασκευάζοντι μὲν οὐκ ἀπόχρη ὅτι ὑπάρχει
δεῖξαι, ἀλλὰ καὶ διότι ὡς γένος ὑπάρχει δεικτέον» (Τοπ. Η.5). Of an accident it
is enough to show that it belongs: «ἐπὶ δὲ τοῦ συμβεβηκότος, ὅτι ὑπάρχει μόνον,
ἱκανὸν δεῖξαι» (Τοπ. Η.5). Only the arguments against the accident serve against
every kind: «μόνα γὰρ τὰ πρὸς τὸ συμβεβηκὸς κοινὰ πάντων τῶν εἰρημένων ἐστίν»
(Τοπ. Η.5). A genus need not belong as a property, nor a property as a genus,
nor an accident as either: «εἰ δὲ μὴ ὡς ἴδιον ὑπάρχει τὸ γένος, οὐδέπω ἀνῄρηται
τὸ γένος» (Τοπ. Η.5) and «Ὁμοίως δὲ καὶ τὸ ἴδιον οὐκ ἀναγκαῖον ὡς γένος, οὐδὲ τὸ
συμβεβηκὸς ὡς γένος ἢ ἴδιον, ἀλλʼ ὑπάρχειν μόνον» (Τοπ. Η.5). Apart from those
common arguments, none pass from one kind to another except against the
definition: «Ὥστʼ οὐ δυνατὸν ἐκ τῶν ἑτέρων πρὸς τὰ ἕτερα ἐπιχειρεῖν ἀλλʼ ἢ ἐπὶ
τοῦ ὁρισμοῦ» (Τοπ. Η.5). The definition is the easiest of all to refute, since
most is given in it: «πάντων ῥᾷστον ὅρον ἀνασκευάσαι· πλεῖστα γὰρ ἐν αὐτῷ τὰ
δεδομένα» (Τοπ. Η.5). The accident is the hardest to refute, since least is
given in it: «Ἀνασκευάζειν δὲ χαλεπώτατον τὸ συμβεβηκός, ὅτι ἐλάχιστα ἐν αὐτῷ
δέδοται» (Τοπ. Η.5). Every other kind is overthrown in two ways, by showing that
it does not belong or that it does not belong in this way, and the accident in
the first alone: «ἐπὶ μὲν τῶν ἄλλων διχῶς ἔστιν ἀνελεῖν, ἢ δείξαντα ὅτι οὐχ
ὑπάρχει ἢ ὅτι οὐχ οὕτως ὑπάρχει, ἐπὶ δὲ τοῦ συμβεβηκότος οὐκ ἔστιν ἀνελεῖν ἀλλʼ
ἢ δείξαντα ὅτι οὐχ ὑπάρχει» (Τοπ. Η.5). A universal accident must be shown to
belong to every case, and one case lacking it refutes it: «κατασκευάζοντι μὲν
γὰρ δεικτέον ὅτι παντί, ἀνασκευάζοντι δʼ ἀπόχρη ἑνὶ δεῖξαι μὴ ὑπάρχον»
(Τοπ. Η.5). A particular one is established by one case, and refuted only by
showing that it belongs to none: «κατασκευάζοντι μὲν γὰρ ἀπόχρη δεῖξαι τινὶ
ὑπάρχον, ἀνασκευάζοντι δὲ δεικτέον ὅτι οὐδενὶ ὑπάρχει» (Τοπ. Η.5). Hypotheses:
`asGenus` stands both for the genus of a definition and for a genus belonging as
one, `proper` both for the proper account of a definition and for a property
belonging alone and converting; the order of `Requirement` is the order in which
the text lists what a definition requires. The number of a kind's requirements
is the model's measure of what is given in it: it reproduces the two extremes
and ties property with genus. Of the other kinds the text makes the property
most like the definition, «Τῶν δʼ ἄλλων τὸ ἴδιον μάλιστα τοιοῦτον» (Τοπ. Η.5),
easier to refute for a reason the model does not represent: «ἀναιρεῖν μὲν γὰρ
ῥᾷον διὰ τὸ ἐκ πολλῶν ὡς ἐπὶ τὸ πολύ» (Τοπ. Η.5). To show that a kind does not
belong in this way is to defeat a requirement beyond `belongs`. Of the
requirements, `belongsOver` decides only `belongs`. The text distinguishes
universal from particular claims for the accident alone, and the crate's
`Πρόβλημα` pairs kind with quantity accordingly; `belongsOver`, like `ὑπάρχει`,
takes only the quantity from the caller and decides over the supplied cases
alone, as `judge` does. With no case of the subject it returns `EmptySubject`, a
case the text does not address. A count of examined cases is positive by its
type, as the crate's `NonZeroUsize` is.

The table of virtues and vices (Β.7 1107a28-1108b10, Β.8 1108b11-1109a19,
Δ.1-8, Ε.5 1133b32-1134a12). Every character triad consists of three
dispositions: «τριῶν δὴ διαθέσεων οὐσῶν, δύο μὲν κακιῶν, τῆς μὲν καθʼ
ὑπερβολὴν τῆς δὲ κατʼ ἔλλειψιν, μιᾶς δʼ ἀρετῆς τῆς μεσότητος» (Β.8
1108b11-13). Many states are unnamed: «πολλὰ δʼ ἐστὶν ἀνώνυμα» (Β.7 1107b1-2),
in particular courage's excess of fearlessness («τῶν δʼ ὑπερβαλλόντων ὁ μὲν τῇ
ἀφοβίᾳ ἀνώνυμος», Β.7 1107b1) and the mean concerning small honours («ὁ δὲ
μέσος ἀνώνυμος», Β.7 1107b29-30). For the extremes of friendliness the text
names only the persons (Β.7 1108a28-30, Δ.6 1127a7-10), so the model-supplied
abstract nouns are marked `modelSupplied` rather than `named`. Against the mean
one extreme is sometimes more opposed: «πρὸς δὲ τὸ μέσον ἀντίκειται μᾶλλον ἐφʼ
ὧν μὲν ἡ ἔλλειψις ἐφʼ ὧν δὲ ἡ ὑπερβολή» (Β.8 1108b35-1109a2); where the mean is
unnamed the extremes appear opposed to each other (Δ.4 1125b24-25). Justice is
not a triad in the same way: «οὐ τὸν αὐτὸν δὲ τρόπον ταῖς ἄλλαις ἀρεταῖς,
ἀλλʼ ὅτι μέσου ἐστίν· ἡ δʼ ἀδικία τῶν ἄκρων» (Ε.5 1133b32-1134a1). Hypotheses:
`CharacterState` lists the 33 states of `ΠΑΣΑΙ_ΑΙ_ΕΞΕΙΣ` (ten triads, courage's
second excess, and justice's dyad), excluding passions (`αἰδώς`, `νέμεσις`,
Β.7 1108a30-b6); `inNamedCatalogue` marks the 29 states of the ten named-mean
rows that correspond to `ethos`'s `ΠΑΝΤΑ_ΤΑ_ΦΑΣΜΑΤΑ`.

Voluntariness, deliberation, and harms (Γ.1 1109b30-1111b3, Γ.2 1111b4-1112a17,
Ε.8 1135a15-1136a9). Involuntary acts are those done by force or through
ignorance: «δοκεῖ δὴ ἀκούσια εἶναι τὰ βίᾳ ἢ διʼ ἄγνοιαν γινόμενα» (Γ.1
1109b35-1110a1). Force has its origin outside the agent: «βίαιον δὲ οὗ ἡ ἀρχὴ
ἔξωθεν, τοιαύτη οὖσα ἐν ᾗ μηδὲν συμβάλλεται ὁ πράττων ἢ ὁ πάσχων» (Γ.1
1110a1-3). Mixed acts are involuntary in the abstract yet voluntary at the time
of action: «καθʼ αὑτὰ μὲν ἀκούσιά ἐστι, νῦν δὲ καὶ ἀντὶ τῶνδε ἑκούσια» (Γ.1
1110b4-5). Acts done through ignorance of particulars are all non-voluntary,
and involuntary only when accompanied by pain and regret: «τὸ δὲ διʼ ἄγνοιαν
οὐχ ἑκούσιον μὲν ἅπαν ἐστίν, ἀκούσιον δὲ τὸ ἐπίλυπον καὶ ἐν μεταμελείᾳ» (Γ.1
1110b18-19). Hypothesis: `throughIgnorance` covers ignorance of the particulars
(Γ.1 1110b33-1111a21), not universal ignorance or acting in ignorance through
intoxication or anger (Γ.1 1110b24-33). In Ε.8, voluntary acts split into
deliberated and unpremeditated: «προελόμενοι μὲν ὅσα προβουλευσάμενοι,
ἀπροαίρετα δὲ ὅσʼ ἀπροβούλευτα» (Ε.8 1135b10-11), and the three kinds of harm
in associations (Ε.8 1135b11-25) yield four cases once harm with ignorance
splits into misfortune and mistake (Ε.8 1135b16-19). Unjust acts require
voluntariness, not knowledge alone (Ε.8 1135a26-28: a grabbed hand), and acting
from choice requires abiding by deliberation, preserving the weak akratic who
deliberates yet acts against it (Η.7 1150b19-21, Η.8 1151a6-10).

Friendship species and conditions (Θ.2 1155b17-1156a5, Θ.3 1156a6-b32). The
lovable is good, pleasant, or useful: «τοῦτο δʼ εἶναι ἀγαθὸν ἢ ἡδὺ ἢ
χρήσιμον» (Θ.2 1155b18-19), with good and pleasure loved as ends and utility as
a means (Θ.2 1155b19-21). Three species of friendship answer the three
lovables: «τρία δὴ τὰ τῆς φιλίας εἴδη, ἰσάριθμα τοῖς φιλητοῖς» (Θ.3 1156a7-8),
ordered here in Θ.2's order (Θ.3 treats them in reverse order). Only perfect
friendship is per se and enduring (Θ.3 1156a16-21, 1156b7-18) and necessarily
joins all three lovables (Θ.3 1156b13-19). The four relation stages follow Θ.2
1155b27-1156a5: affection without goodwill for the other's sake (such as
toward inanimate objects, Θ.2 1155b27-31, or self-interestedly toward a
person, Ι.5 1167a15-18), unilateral goodwill, hidden reciprocal goodwill, and
friendship («δεῖ ἄρα εὐνοεῖν ἀλλήλοις καὶ βούλεσθαι τἀγαθὰ μὴ λανθάνοντας»,
Θ.2 1156a3-4).

Intellectual states (Ζ.2 1139a3-17, Ζ.3-7 1139b14-1141b23, Ζ.12 1144a1-3).
The soul attains truth by affirmation or denial in five states: «ταῦτα δʼ ἐστὶ
τέχνη ἐπιστήμη φρόνησις σοφία νοῦς» (Ζ.3 1139b16-17), listed here in that
order. The rational soul splits into `scientific` (`ἐπιστημονικόν`, what
cannot be otherwise) and `calculative` (`λογιστικόν`, what can be otherwise,
Ζ.2 1139a6-15). Hypotheses: `comprehension` models Ζ.6's theoretical `νοῦς` of
the undemonstrable first principles of the demonstrable (Ζ.6 1140b31-1141a8),
not Ζ.11's practical `νοῦς` of ultimates; `wisdom` models unqualified wisdom
(Ζ.7 1141a12-20, 1141b2-3), not craft excellence (Ζ.7 1141a9-12). Wisdom and
practical wisdom are the respective virtues of the two rational parts (Ζ.5
1140b24-28, Ζ.12 1144a1-3).

Particular justice and transactions (Ε.2 1130b30-1131a9, Ε.3 1131a10-b24, Ε.4
1131b25-1132b20). Particular justice divides into distributive justice in
distributions (using geometric proportion according to worth) and corrective
justice in transactions (using arithmetic proportion treating persons as equal,
Ε.2 1130b30-1131a1, Ε.3 1131a25-26, 1131b12-13, Ε.4 1132a1-5). Transactions
divide into voluntary, clandestine involuntary, and violent involuntary (Ε.2
1131a1-9). `geometric_alternando_and_whole` proves Ε.3 1131b5-10's alternando
and whole-to-whole identities over `ℕ+`; `arithmetic_restoration` proves Ε.4
1132a25-b6's double-difference and bisection restoration identities over `ℕ`.

Household analogies of constitutions (Θ.7 1158b11-14, Θ.10 1160b22-1161a9, Θ.11
1161a10-b8). The three right household associations (paternal, marital,
siblings) biject with the three right constitutions (kingship, aristocracy,
timocracy), with siblings alone in equality and the other two in superiority.
All nine household likenesses named in Θ.10 cover all six constitutions (one per
right constitution, two per deviation), and master-to-slave is the unique
likeness whose household rightness in Θ.10 1160b30-32 diverges from the
rightness of its constitutional analogue (`tyranny`).

Self-control, acrasia, and endurance (Η.1 1145a15-27, Η.7 1150a9-b28, Η.8
1150b29-1151a28, Η.9 1151b23-1152a6). The three avoidable character kinds
(vice, acrasia, brutishness) biject with their opposites (virtue, self-control,
heroic/divine virtue), with heroic virtue and brutishness outside the human
rank. The four human states regarding bodily pleasures (continent, temperate,
acratic, intemperate; omitting Η.9 1151b23-32's rare deficiency) are uniquely
separated by principle preservation, bad appetites, acting by reason, and
acting by choice. Endurance/softness and self-control/acrasia partition
pleasure and pain by prevailing vs yielding, and the two species of acrasia
(impetuosity, weakness) biject with `Deliberation` with impetuosity strictly
better than weakness (Η.8 1151a1-5).

Soul parts, virtue genera, ends, goods, and lives (Α.5 1095b14-1096a10, Α.7
1097a25-b6, Α.8 1098b12-16, Α.13 1102a27-1103a10, Β.1 1103a14-18). The soul
splits by participation in reason into vegetative, appetitive (the unique part
both irrational and sharing in reason), and properly rational, grounding the
two virtue genera (intellectual from teaching, character from habit). Ends
split into instrumental, dual, and unqualifiedly complete under a strict total
order; goods split into external, of the soul (uniquely chief), and of the
body; and the three prominent lives (enjoyment, political, contemplative)
exclude the forced money-maker's life (Α.5 1096a5-7).

Activity, motion, and contemplative happiness (Κ.3 1173a29-b4, Κ.4 1174a13-b33,
Κ.7 1177a12-1178a8, Κ.8 1178a9-b35). Activity (whole in the now, without speed)
separates from motion (incomplete in parts, admitting speed). Primary
(contemplative) and secondary (practical) happiness biject with `RationalPart`,
each led by the unique virtue of its rational part from Ζ.12 (`wisdom` vs
`practicalWisdom`) and mapping to the contemplative and political lives of Α.5
(never the life of enjoyment). Across gods, humans, and other animals,
happiness holds iff contemplation is shared (Κ.8 1178b24-29).
-/

set_option autoImplicit false

namespace Divisions

/-! ## The predicables -/

/-- What a predicate is to its subject: τὸ κατηγορούμενον πρὸς τὸ πρᾶγμα. -/
inductive Predicable where
  /-- Ὅρος. -/
  | definition
  /-- Ἴδιον. -/
  | property
  /-- Γένος, the differentia ranked with it. -/
  | genus
  /-- Συμβεβηκός. -/
  | accident
  deriving DecidableEq, Fintype

/-- The differentiae of a predicate: the first test, and the second it selects. -/
inductive PredicableDifferentiae where
  /-- Ἀντικατηγορούμενον; `essence`: it signifies τὸ τί ἦν εἶναι. -/
  | convertible (essence : Bool)
  /-- Μὴ ἀντικατηγορούμενον; `inDefinition`: it is τῶν ἐν τῷ ὁρισμῷ λεγομένων. -/
  | notConvertible (inDefinition : Bool)
  deriving DecidableEq, Fintype

/-- The species the differentiae determine. -/
-- ethica:begin predicable
def predicable : PredicableDifferentiae → Predicable
  | .convertible true => .definition
  | .convertible false => .property
  | .notConvertible true => .genus
  | .notConvertible false => .accident
-- ethica:end predicable

/-- The differentiae of a species, written independently of `predicable`. -/
def Predicable.differentiae : Predicable → PredicableDifferentiae
  | .definition => .convertible true
  | .property => .convertible false
  | .genus => .notConvertible true
  | .accident => .notConvertible false

/-- The two maps are inverse, and there are exactly four predicables. -/
theorem predicable_division :
    (∀ d, (predicable d).differentiae = d) ∧ (∀ p, predicable p.differentiae = p) ∧
      Fintype.card Predicable = 4 := by
  decide

/-! ## Judging a predicate over supplied cases -/

/-- The caller's premise on how the predicate stands to the subject's definition. -/
inductive Premise where
  /-- Τὸ τί ἦν εἶναι: it signifies the essence. -/
  | essence
  /-- Τῶν ἐν τῷ ὁρισμῷ λεγομένων: a genus or differentia, not the whole account. -/
  | inDefinition
  /-- Ἔξω τοῦ ὁρισμοῦ: nothing said in the definition. -/
  | outside
  deriving DecidableEq, Fintype

/-- Why `judge` returns no predicable. Indices count supplied cases from zero. -/
inductive JudgeError where
  /-- No supplied case falls under the subject. -/
  | emptySubject
  /-- Οὐκ ἀντικατηγορεῖται: the premise is `essence`; the first case where subject and
  predicate come apart. -/
  | notConvertible (case : Nat)
  /-- Οὐχ ὑπάρχει παντί: the premise is `inDefinition`; the first subject case lacking
  the predicate. -/
  | notOfEvery (case : Nat)
  /-- Οὐχ ὑπάρχει: the premise is `outside`; no subject case has the predicate. -/
  | notPresent
  deriving DecidableEq

/-- Mirrors `κρίνειν`. Every verdict passes through `predicable`. A convertible predicate
is a property under any premise but `essence`. -/
def judge {α : Type} (cases : List α) (subject predicate : α → Bool) (premise : Premise) :
    Except JudgeError Predicable :=
  if cases.any subject then
    match cases.findIdx? (fun c => subject c != predicate c), premise with
    | none, .essence => .ok (predicable (.convertible true))
    | none, _ => .ok (predicable (.convertible false))
    | some i, .essence => .error (.notConvertible i)
    | some _, .inDefinition =>
      match cases.findIdx? (fun c => subject c && !predicate c) with
      | none => .ok (predicable (.notConvertible true))
      | some j => .error (.notOfEvery j)
    | some _, .outside =>
      if cases.any (fun c => subject c && predicate c) then
        .ok (predicable (.notConvertible false))
      else .error .notPresent
  else .error .emptySubject

private theorem agree_of_none {α : Type} {cases : List α} {subject predicate : α → Bool}
    (none : cases.findIdx? (fun c => subject c != predicate c) = none) :
    ∀ c ∈ cases, subject c = predicate c := by
  intro c mem
  simpa using List.findIdx?_eq_none_iff.mp none c mem

/-- Once some case falls under the subject, any one case that separates subject and
predicate refutes the premise `essence`, whatever the other cases; the error names the
first separating case. -/
theorem refute_by_one {α : Type} (cases : List α) (subject predicate : α → Bool) {c : α}
    (mem : c ∈ cases) (apart : subject c ≠ predicate c) (named : ∃ s ∈ cases, subject s) :
    ∃ i, ∃ h : i < cases.length, subject cases[i] ≠ predicate cases[i] ∧
      (∀ j (_ : j < i), subject cases[j] = predicate cases[j]) ∧
      judge cases subject predicate .essence = .error (.notConvertible i) := by
  obtain ⟨i, found⟩ : ∃ i, cases.findIdx? (fun c => subject c != predicate c) = some i := by
    cases search : cases.findIdx? (fun c => subject c != predicate c) with
    | none => exact absurd (agree_of_none search c mem) apart
    | some i => exact ⟨i, rfl⟩
  obtain ⟨len, sep, first⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have any : cases.any subject = true := List.any_eq_true.mpr named
  refine ⟨i, len, by simpa using sep, fun j hj => by simpa using first j hj, ?_⟩
  simp [judge, any, found]

/-- A `definition` verdict requires every supplied case to agree on subject and
predicate, under any premise. -/
theorem establish_needs_all {α : Type} (cases : List α) (subject predicate : α → Bool)
    (premise : Premise) (verdict : judge cases subject predicate premise = .ok .definition) :
    ∀ c ∈ cases, subject c = predicate c := by
  unfold judge at verdict
  split at verdict
  · split at verdict
    · exact agree_of_none ‹_›
    · exact agree_of_none ‹_›
    · cases verdict
    · split at verdict
      · simp [predicable] at verdict
      · cases verdict
    · split at verdict
      · simp [predicable] at verdict
      · cases verdict
  · cases verdict

/-! ## The constitutions -/

/-- Τὸ κύριον: who is sovereign. -/
inductive Ruler where
  /-- Εἷς. -/
  | one
  /-- Ὀλίγοι. -/
  | few
  /-- Πολλοί. -/
  | many
  deriving DecidableEq, Fintype

/-- Τὸ συμφέρον: whose advantage the sovereign serves. -/
inductive Aim where
  /-- Κοινόν. -/
  | common
  /-- Ἴδιον. -/
  | own
  deriving DecidableEq, Fintype

/-- Ὀρθὴ πολιτεία. -/
inductive Correct where
  /-- Βασιλεία. -/
  | kingship
  /-- Ἀριστοκρατία. -/
  | aristocracy
  /-- Τιμοκρατία. -/
  | timocracy
  deriving DecidableEq, Fintype

/-- Παρέκβασις. -/
inductive Deviation where
  /-- Τυραννίς. -/
  | tyranny
  /-- Ὀλιγαρχία. -/
  | oligarchy
  /-- Δημοκρατία. -/
  | democracy
  deriving DecidableEq, Fintype

/-- Πολιτεία, ὀρθὴ ἢ παρέκβασις. -/
inductive Constitution where
  /-- Ὀρθή. -/
  | correct (c : Correct)
  /-- Παρέκβασις. -/
  | deviation (d : Deviation)
  deriving DecidableEq, Fintype

/-- The constitution the sovereign and its aim determine. -/
-- ethica:begin constitution
def constitution : Ruler × Aim → Constitution
  | (.one, .common) => .correct .kingship
  | (.few, .common) => .correct .aristocracy
  | (.many, .common) => .correct .timocracy
  | (.one, .own) => .deviation .tyranny
  | (.few, .own) => .deviation .oligarchy
  | (.many, .own) => .deviation .democracy
-- ethica:end constitution

/-- The differentiae of a constitution, written independently of `constitution`. -/
def Constitution.differentiae : Constitution → Ruler × Aim
  | .correct .kingship => (.one, .common)
  | .correct .aristocracy => (.few, .common)
  | .correct .timocracy => (.many, .common)
  | .deviation .tyranny => (.one, .own)
  | .deviation .oligarchy => (.few, .own)
  | .deviation .democracy => (.many, .own)

/-- The 3 × 2 differentiae are in bijection with the six constitutions. -/
theorem constitution_division :
    (∀ k, (constitution k).differentiae = k) ∧ (∀ c, constitution c.differentiae = c) ∧
      Fintype.card Constitution = 6 := by
  decide

/-- The deviation of each correct form. -/
-- ethica:begin deviation
def Correct.deviation : Correct → Deviation
  | .kingship => .tyranny
  | .aristocracy => .oligarchy
  | .timocracy => .democracy
-- ethica:end deviation

/-- Each sovereign's own-advantage form is the deviation of its common-advantage form:
a correct form and its deviation have the same sovereign. -/
theorem deviation_shares_ruler :
    ∀ (r : Ruler) (c : Correct),
      constitution (r, .common) = .correct c → constitution (r, .own) = .deviation c.deviation := by
  decide

/-- Exactly the deviations serve the sovereign's own advantage. -/
theorem deviation_serves_own :
    ∀ k : Ruler × Aim, (∃ d, constitution k = .deviation d) ↔ k.2 = .own := by
  decide

/-- Rank among the correct forms; higher is better. -/
-- ethica:begin better
def Correct.better : Correct → Nat
  | .kingship => 2
  | .aristocracy => 1
  | .timocracy => 0
-- ethica:end better

/-- Rank among the deviations; higher is worse. -/
-- ethica:begin worse
def Deviation.worse : Deviation → Nat
  | .tyranny => 2
  | .oligarchy => 1
  | .democracy => 0
-- ethica:end worse

/-- Each rank counts the forms of its kind ranked strictly below it. -/
theorem ranks_count_below :
    (∀ a : Correct, a.better = (Finset.univ.filter fun b : Correct => b.better < a.better).card) ∧
      ∀ d : Deviation,
        d.worse = (Finset.univ.filter fun e : Deviation => e.worse < d.worse).card := by
  decide

/-- Kingship is strictly best and timocracy strictly worst of the correct forms. -/
theorem correct_extremes :
    (∀ a : Correct, a ≠ .kingship → a.better < Correct.kingship.better) ∧
      ∀ a : Correct, a ≠ .timocracy → Correct.timocracy.better < a.better := by
  decide

/-- Tyranny is strictly worst and democracy strictly least bad of the deviations. -/
theorem deviation_extremes :
    (∀ d : Deviation, d ≠ .tyranny → d.worse < Deviation.tyranny.worse) ∧
      ∀ d : Deviation, d ≠ .democracy → Deviation.democracy.worse < d.worse := by
  decide

/-- The better correct form has the worse deviation, over all pairs. -/
theorem ranking_reversal :
    ∀ a b : Correct, a.better > b.better ↔ a.deviation.worse > b.deviation.worse := by
  decide

/-! ## Wealth, not number -/

/-- Πλῆθος: how many the sovereigns are, in a deviation not a monarchy. -/
inductive Number where
  /-- Ὀλίγοι. -/
  | few
  /-- Πολλοί. -/
  | many
  deriving DecidableEq, Fintype

/-- Πόρος: whether the sovereigns are well off. -/
inductive Wealth where
  /-- Εὔποροι. -/
  | rich
  /-- Ἄποροι. -/
  | poor
  deriving DecidableEq, Fintype

/-- The `Ruler` a number names. -/
def Number.ruler : Number → Ruler
  | .few => .few
  | .many => .many

/-- The four cases: the rich few, the many rich, the few poor, the many poor. The many
rich, raised first in the puzzles (Πολ. Γ.8 1279b20-22), precede the few poor. -/
def sovereigns : List (Number × Wealth) :=
  [(.few, .rich), (.many, .rich), (.few, .poor), (.many, .poor)]

/-- `sovereigns` lists every case once. -/
theorem sovereigns_enumerate : sovereigns.Nodup ∧ ∀ k, k ∈ sovereigns := by
  decide

/-- By number, as the division by sovereign and aim gives it: the few rule an oligarchy,
the many a democracy. Rows in `sovereigns` order. -/
-- ethica:begin byNumber
def byNumber : Number × Wealth → Deviation
  | (.few, .rich) => .oligarchy
  | (.many, .rich) => .democracy
  | (.few, .poor) => .oligarchy
  | (.many, .poor) => .democracy
-- ethica:end byNumber

/-- By wealth: the rich rule an oligarchy, the poor a democracy, however many they are
(Πολ. Γ.8 1280a1-3). Rows in `sovereigns` order. -/
-- ethica:begin byWealth
def byWealth : Number × Wealth → Deviation
  | (.few, .rich) => .oligarchy
  | (.many, .rich) => .oligarchy
  | (.few, .poor) => .democracy
  | (.many, .poor) => .democracy
-- ethica:end byWealth

/-- `byNumber` is the division by sovereign and aim, read in its own-advantage column. -/
theorem by_number_from_iii7 :
    ∀ k : Number × Wealth, constitution (k.1.ruler, .own) = .deviation (byNumber k) := by
  decide

/-- Under `byWealth`, number makes no difference. -/
theorem by_wealth_ignores_number : ∀ w : Wealth, byWealth (.few, w) = byWealth (.many, w) := by
  decide

/-- The two definitions agree exactly on the rich few and the many poor. -/
theorem iii8_agree_iff :
    ∀ k : Number × Wealth, byNumber k = byWealth k ↔ k = (.few, .rich) ∨ k = (.many, .poor) := by
  decide

/-- The subject: oligarchy by wealth. -/
def oligarchyByWealth (k : Number × Wealth) : Bool := byWealth k == .oligarchy

/-- The predicate: the few are sovereign. -/
def fewRule (k : Number × Wealth) : Bool := k.1 == .few

/-- Taken as outside the definition of oligarchy, rule by the few is an accident, the
Politics' verdict on number (Πολ. Γ.8 1279b34-36). The other two premises are refuted
(`number_definition_refuted`, `number_not_in_definition`), so this is the only verdict
the four cases allow. -/
theorem number_is_accident :
    judge sovereigns oligarchyByWealth fewRule .outside = .ok .accident := by
  decide

/-- Taking rule by the few as the essence of oligarchy is refuted, first at the many rich. -/
theorem number_definition_refuted :
    ∃ i, judge sovereigns oligarchyByWealth fewRule .essence = .error (.notConvertible i) ∧
      sovereigns[i]? = some (.many, .rich) :=
  ⟨1, by decide⟩

/-- Rule by the few is no genus or differentia of oligarchy: the many rich lack it. -/
theorem number_not_in_definition :
    ∃ i, judge sovereigns oligarchyByWealth fewRule .inDefinition = .error (.notOfEvery i) ∧
      sovereigns[i]? = some (.many, .rich) :=
  ⟨1, by decide⟩

/-! ## Friendship in the deviations -/

/-- The comparisons Θ.11 states, for an amount of friendship `f`: least in the worst
deviation, and more in democracy than in tyranny. Under `Deviation.worse` the second
follows from the first (`friendship_democracy_follows`); it is kept because Θ.11 states it
apart. -/
abbrev FriendshipStated (f : Deviation → Nat) : Prop :=
  (∀ d : Deviation, (∀ e : Deviation, e.worse ≤ d.worse) → ∀ e, e ≠ d → f d < f e) ∧
    f .tyranny < f .democracy

/-- Least friendship in the worst deviation already puts tyranny below democracy. -/
theorem friendship_democracy_follows (f : Deviation → Nat)
    (least : ∀ d : Deviation, (∀ e : Deviation, e.worse ≤ d.worse) → ∀ e, e ≠ d → f d < f e) :
    f .tyranny < f .democracy :=
  least .tyranny (by decide) .democracy (by decide)

/-- Friendship rising from tyranny through oligarchy to democracy. -/
def moreInDemocracy : Deviation → Nat
  | .tyranny => 0
  | .oligarchy => 1
  | .democracy => 2

/-- Friendship rising from tyranny through democracy to oligarchy. -/
def moreInOligarchy : Deviation → Nat
  | .tyranny => 0
  | .oligarchy => 2
  | .democracy => 1

/-- Two strict total orders satisfy every stated comparison and disagree on oligarchy
against democracy: the stated comparisons leave that pair open. -/
theorem friendship_left_open :
    (∀ a b, moreInDemocracy a = moreInDemocracy b → a = b) ∧
      (∀ a b, moreInOligarchy a = moreInOligarchy b → a = b) ∧
      FriendshipStated moreInDemocracy ∧ FriendshipStated moreInOligarchy ∧
      moreInDemocracy .oligarchy < moreInDemocracy .democracy ∧
      moreInOligarchy .democracy < moreInOligarchy .oligarchy := by
  decide

/-! ## The kinds of rhetoric -/

/-- Τὰ κρινόμενα: what the judge judges. -/
inductive Judged where
  /-- Τὰ μέλλοντα. -/
  | future
  /-- Τὰ γεγενημένα. -/
  | past
  deriving DecidableEq, Fintype

/-- Ὁ ἀκροατής. -/
inductive Hearer where
  /-- Θεωρός. -/
  | spectator
  /-- Κριτής. -/
  | judge (j : Judged)
  deriving DecidableEq, Fintype

/-- Τὰ τρία τῆς ῥητορικῆς εἴδη. -/
inductive Rhetoric where
  /-- Συμβουλευτικόν. -/
  | deliberative
  /-- Δικανικόν. -/
  | forensic
  /-- Ἐπιδεικτικόν. -/
  | epideictic
  deriving DecidableEq, Fintype

/-- Ὁ χρόνος. -/
inductive Time where
  /-- Ὁ μέλλων. -/
  | future
  /-- Ὁ γενόμενος. -/
  | past
  /-- Ὁ παρών. -/
  | present
  deriving DecidableEq, Fintype

/-- Τὸ τέλος, each with its contrary. -/
inductive End where
  /-- Τὸ συμφέρον, and τὸ βλαβερόν. -/
  | advantageous
  /-- Τὸ δίκαιον, and τὸ ἄδικον. -/
  | just
  /-- Τὸ καλόν, and τὸ αἰσχρόν. -/
  | noble
  deriving DecidableEq, Fintype

/-- The kind of rhetoric the hearer determines. -/
-- ethica:begin rhetoric
def rhetoric : Hearer → Rhetoric
  | .judge .future => .deliberative
  | .judge .past => .forensic
  | .spectator => .epideictic
-- ethica:end rhetoric

/-- The hearer of a kind, written independently of `rhetoric`. -/
def Rhetoric.differentiae : Rhetoric → Hearer
  | .deliberative => .judge .future
  | .forensic => .judge .past
  | .epideictic => .spectator

/-- The two maps are inverse, and there are exactly three kinds. -/
theorem rhetoric_division :
    (∀ h, (rhetoric h).differentiae = h) ∧ (∀ r, rhetoric r.differentiae = r) ∧
      Fintype.card Rhetoric = 3 := by
  decide

/-- The most proper time of each kind. -/
-- ethica:begin time
def Rhetoric.time : Rhetoric → Time
  | .deliberative => .future
  | .forensic => .past
  | .epideictic => .present
-- ethica:end time

/-- The end of each kind. -/
-- ethica:begin end
def Rhetoric.end : Rhetoric → End
  | .deliberative => .advantageous
  | .forensic => .just
  | .epideictic => .noble
-- ethica:end end

/-- The most proper time of the kind each hearer determines: the future for a judge of
things to come, the past for a judge of things done, the present for a spectator. -/
theorem time_of_hearer :
    (rhetoric (.judge .future)).time = .future ∧ (rhetoric (.judge .past)).time = .past ∧
      (rhetoric .spectator).time = .present := by
  decide

/-- The end of the kind each hearer determines: the advantageous for a judge of things to
come, the just for a judge of things done, the noble for a spectator (Ῥητ. Α.3
1358b20-29). -/
theorem end_of_hearer :
    (rhetoric (.judge .future)).end = .advantageous ∧ (rhetoric (.judge .past)).end = .just ∧
      (rhetoric .spectator).end = .noble := by
  decide

/-- No two kinds share a time. -/
theorem time_injective : ∀ a b : Rhetoric, a.time = b.time → a = b := by
  decide

/-- No two kinds share an end. -/
theorem end_injective : ∀ a b : Rhetoric, a.end = b.end → a = b := by
  decide

/-! ## Establishing and refuting -/

/-- Δεικτέον: what establishing a predicate must show, in the order in which Τοπ. Η.5 lists what
a definition requires. -/
inductive Requirement where
  /-- Ὑπάρχον: that it belongs. -/
  | belongs
  /-- Γένος: that it belongs as a genus; of a definition, that the genus given is one. -/
  | asGenus
  /-- Ἴδιον: that it belongs to the subject alone and converts with it; of a definition, that the
  account is proper. -/
  | proper
  /-- Τὸ τί ἦν εἶναι: that it signifies the essence. -/
  | essence
  deriving DecidableEq, Fintype

/-- What establishing each kind requires. -/
-- ethica:begin requirements
def Predicable.requirements : Predicable → List Requirement
  | .definition => [.belongs, .asGenus, .proper, .essence]
  | .property => [.belongs, .proper]
  | .genus => [.belongs, .asGenus]
  | .accident => [.belongs]
-- ethica:end requirements

/-- Mirrors `ἐπιχειρεῖν_ἐκ`: whether the arguments against `other` serve against `p`, that is,
whether `p` requires all that `other` does. The arguments against a kind serve against it. -/
def Predicable.argueFrom (p other : Predicable) : Bool :=
  other.requirements.all p.requirements.contains

/-- Every kind requires what the accident requires, and belonging is the one requirement all
four share. -/
theorem accident_common :
    (∀ p : Predicable, ∀ r ∈ Predicable.accident.requirements, r ∈ p.requirements) ∧
      ∀ r : Requirement, (∀ p : Predicable, r ∈ p.requirements) ↔ r = .belongs := by
  decide

/-- The arguments against `q` serve against `p` exactly when `p` is `q`, `p` is the definition or
`q` is the accident: over all sixteen pairs, the diagonal included. -/
theorem argue_from_iff :
    ∀ p q : Predicable, p.argueFrom q = true ↔ p = q ∨ p = .definition ∨ q = .accident := by
  decide

/-- The definition requires strictly the most, the accident strictly the fewest, and property
and genus require as many as each other. -/
theorem requirement_extremes :
    (∀ p : Predicable, p ≠ .definition →
        p.requirements.length < Predicable.definition.requirements.length) ∧
      (∀ p : Predicable, p ≠ .accident →
        Predicable.accident.requirements.length < p.requirements.length) ∧
      Predicable.property.requirements.length = Predicable.genus.requirements.length := by
  decide

/-- Every kind is overthrown by showing that it does not belong; every kind but the accident also
by showing that it does not belong in this way, through a requirement beyond belonging. -/
theorem two_ways_but_accident :
    ∀ p : Predicable, Requirement.belongs ∈ p.requirements ∧
      ((∃ r ∈ p.requirements, r ≠ .belongs) ↔ p ≠ .accident) := by
  decide

/-- Each kind lists each requirement at most once, in the order of `Requirement`. -/
theorem requirements_in_order :
    ∀ p : Predicable, (p.requirements.map Requirement.ctorIdx).Pairwise (· < ·) := by
  decide

/-- The tests of Τοπ. Α.8 recur among the requirements: a kind must be shown proper exactly when
it converts, and to signify the essence exactly when it converts and signifies the essence. -/
theorem requirements_from_differentiae :
    ∀ p : Predicable,
      (Requirement.proper ∈ p.requirements ↔ ∃ e, p.differentiae = .convertible e) ∧
        (Requirement.essence ∈ p.requirements ↔ p.differentiae = .convertible true) := by
  decide

/-! ## A claim of belonging over supplied cases -/

/-- Ποσόν: whether a claim is of every case of the subject or of some. -/
inductive Quantity where
  /-- Καθόλου: of every case. -/
  | universal
  /-- Ἐπὶ μέρους: of some case. -/
  | particular
  deriving DecidableEq, Fintype

/-- Κατασκευή: how a claim of belonging is established. Indices count supplied cases from
zero. -/
inductive Establishment where
  /-- Παντὶ ὑπάρχον: every case of the subject has the predicate; how many cases of the subject
  there are, all examined. -/
  | allHave (count : ℕ+)
  /-- Τινὶ ὑπάρχον: the first case of the subject that has the predicate. -/
  | oneHas (case : Nat)
  deriving DecidableEq

/-- Ἀνασκευή: how a claim of belonging is refuted. Indices count supplied cases from zero. -/
inductive Refutation where
  /-- Ἑνὶ μὴ ὑπάρχον: the first case of the subject that lacks the predicate. -/
  | oneLacks (case : Nat)
  /-- Οὐδενὶ ὑπάρχον: no case of the subject has the predicate; how many cases of the subject
  there are, all examined. -/
  | noneHas (count : ℕ+)
  deriving DecidableEq

/-- Κενὸν πρᾶγμα: no supplied case falls under the subject, so the claim is neither established
nor refuted. -/
structure EmptySubject where
  deriving DecidableEq

/-- Mirrors `ὑπάρχει`: whether the predicate belongs to every case of the subject, or to some,
over the supplied cases alone. The inner result is the verdict. -/
def belongsOver {α : Type} (cases : List α) (subject predicate : α → Bool) (quantity : Quantity) :
    Except EmptySubject (Except Refutation Establishment) :=
  if named : cases.any subject then
    let count : ℕ+ := ⟨cases.countP subject, List.countP_pos_iff.mpr (List.any_eq_true.mp named)⟩
    .ok <| match quantity with
      | .universal =>
        match cases.findIdx? (fun c => subject c && !predicate c) with
        | none => .ok (.allHave count)
        | some i => .error (.oneLacks i)
      | .particular =>
        match cases.findIdx? (fun c => subject c && predicate c) with
        | some i => .ok (.oneHas i)
        | none => .error (.noneHas count)
  else .error {}

/-- One case of the subject lacking the predicate refutes a universal claim, whatever the other
cases; the refutation names the first such case. -/
theorem universal_refuted_by_one {α : Type} (cases : List α) (subject predicate : α → Bool)
    {c : α} (mem : c ∈ cases) (named : subject c = true) (lacks : predicate c = false) :
    ∃ i, ∃ h : i < cases.length, subject cases[i] = true ∧ predicate cases[i] = false ∧
      (∀ j (_ : j < i), subject cases[j] = true → predicate cases[j] = true) ∧
      belongsOver cases subject predicate .universal = .ok (.error (.oneLacks i)) := by
  obtain ⟨i, found⟩ : ∃ i, cases.findIdx? (fun c => subject c && !predicate c) = some i := by
    cases search : cases.findIdx? (fun c => subject c && !predicate c) with
    | none => simpa [named, lacks] using List.findIdx?_eq_none_iff.mp search c mem
    | some i => exact ⟨i, rfl⟩
  obtain ⟨len, hit, first⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have any : cases.any subject = true := List.any_eq_true.mpr ⟨c, mem, named⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  refine ⟨i, len, hit.1, hit.2, fun j hj s => by simpa [s] using first j hj, ?_⟩
  simp [belongsOver, any, found]

/-- A universal claim is established only when every case of the subject has the predicate, and
its establishment counts them all. -/
theorem universal_established_needs_all {α : Type} (cases : List α)
    (subject predicate : α → Bool) {e : Establishment}
    (shown : belongsOver cases subject predicate .universal = .ok (.ok e)) :
    (∀ c ∈ cases, subject c = true → predicate c = true) ∧
      ∃ n : ℕ+, e = .allHave n ∧ n.val = cases.countP subject := by
  unfold belongsOver at shown
  split at shown
  · cases found : cases.findIdx? (fun c => subject c && !predicate c) with
    | some i => simp [found] at shown
    | none =>
      simp only [found, Except.ok.injEq] at shown
      refine ⟨fun c mem s => ?_, _, shown.symm, rfl⟩
      simpa [s] using List.findIdx?_eq_none_iff.mp found c mem
  · cases shown

/-- One case of the subject having the predicate establishes a particular claim, whatever the
other cases; the establishment names the first such case. -/
theorem particular_established_by_one {α : Type} (cases : List α) (subject predicate : α → Bool)
    {c : α} (mem : c ∈ cases) (named : subject c = true) (has : predicate c = true) :
    ∃ i, ∃ h : i < cases.length, subject cases[i] = true ∧ predicate cases[i] = true ∧
      (∀ j (_ : j < i), subject cases[j] = true → predicate cases[j] = false) ∧
      belongsOver cases subject predicate .particular = .ok (.ok (.oneHas i)) := by
  obtain ⟨i, found⟩ : ∃ i, cases.findIdx? (fun c => subject c && predicate c) = some i := by
    cases search : cases.findIdx? (fun c => subject c && predicate c) with
    | none => simpa [named, has] using List.findIdx?_eq_none_iff.mp search c mem
    | some i => exact ⟨i, rfl⟩
  obtain ⟨len, hit, first⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have any : cases.any subject = true := List.any_eq_true.mpr ⟨c, mem, named⟩
  simp only [Bool.and_eq_true] at hit
  refine ⟨i, len, hit.1, hit.2, fun j hj s => by simpa [s] using first j hj, ?_⟩
  simp [belongsOver, any, found]

/-- A particular claim is refuted only when no case of the subject has the predicate, and its
refutation counts them all. -/
theorem particular_refuted_needs_all {α : Type} (cases : List α) (subject predicate : α → Bool)
    {r : Refutation} (refuted : belongsOver cases subject predicate .particular = .ok (.error r)) :
    (∀ c ∈ cases, subject c = true → predicate c = false) ∧
      ∃ n : ℕ+, r = .noneHas n ∧ n.val = cases.countP subject := by
  unfold belongsOver at refuted
  split at refuted
  · cases found : cases.findIdx? (fun c => subject c && predicate c) with
    | some i => simp [found] at refuted
    | none =>
      simp only [found, Except.ok.injEq, Except.error.injEq] at refuted
      refine ⟨fun c mem s => ?_, _, refuted.symm, rfl⟩
      simpa [s] using List.findIdx?_eq_none_iff.mp found c mem
  · cases refuted

/-- No claim is judged without a case of the subject; with one, a claim is established exactly
when it is not refuted. -/
theorem established_iff_not_refuted {α : Type} (cases : List α) (subject predicate : α → Bool)
    (quantity : Quantity) :
    (belongsOver cases subject predicate quantity = .error {} ↔
        ∀ c ∈ cases, subject c = false) ∧
      ((∃ e, belongsOver cases subject predicate quantity = .ok (.ok e)) ↔
        (∃ c ∈ cases, subject c = true) ∧
          ¬∃ r, belongsOver cases subject predicate quantity = .ok (.error r)) := by
  by_cases any : cases.any subject = true
  · obtain ⟨c, mem, s⟩ := List.any_eq_true.mp any
    refine ⟨⟨fun h => by simp [belongsOver, any] at h, fun none => by simp [none c mem] at s⟩, ?_⟩
    cases quantity <;> simp only [belongsOver, dif_pos any] <;> split <;> simp <;>
      exact ⟨c, mem, s⟩
  · have none : ∀ c ∈ cases, subject c = false := by simpa using any
    simpa [belongsOver, any] using none

/-- A universal claim is refuted exactly when some case of the subject lacks the predicate; a
particular claim is established exactly when some case of the subject has it. -/
theorem belongs_over_cases {α : Type} (cases : List α) (subject predicate : α → Bool) :
    ((∃ r, belongsOver cases subject predicate .universal = .ok (.error r)) ↔
        ∃ c ∈ cases, subject c = true ∧ predicate c = false) ∧
      ((∃ e, belongsOver cases subject predicate .particular = .ok (.ok e)) ↔
        ∃ c ∈ cases, subject c = true ∧ predicate c = true) := by
  refine ⟨⟨fun ⟨r, refuted⟩ => ?_, fun ⟨c, mem, s, l⟩ => ?_⟩,
    ⟨fun ⟨e, shown⟩ => ?_, fun ⟨c, mem, s, h⟩ => ?_⟩⟩
  · unfold belongsOver at refuted
    split at refuted
    · cases found : cases.findIdx? (fun c => subject c && !predicate c) with
      | none => simp [found] at refuted
      | some i =>
        obtain ⟨len, hit, -⟩ := List.findIdx?_eq_some_iff_getElem.mp found
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
        exact ⟨cases[i], List.getElem_mem len, hit⟩
    · cases refuted
  · obtain ⟨i, -, -, -, -, refuted⟩ := universal_refuted_by_one cases subject predicate mem s l
    exact ⟨_, refuted⟩
  · unfold belongsOver at shown
    split at shown
    · cases found : cases.findIdx? (fun c => subject c && predicate c) with
      | none => simp [found] at shown
      | some i =>
        obtain ⟨len, hit, -⟩ := List.findIdx?_eq_some_iff_getElem.mp found
        simp only [Bool.and_eq_true] at hit
        exact ⟨cases[i], List.getElem_mem len, hit⟩
    · cases shown
  · obtain ⟨i, -, -, -, -, shown⟩ := particular_established_by_one cases subject predicate mem s h
    exact ⟨_, shown⟩

/-- To refute a claim is to establish its denial: a universal claim falls at the case that
establishes the particular denial, a particular claim with the count that establishes the
universal denial. -/
theorem refuting_establishes_the_denial {α : Type} (cases : List α)
    (subject predicate : α → Bool) :
    (∀ i, belongsOver cases subject predicate .universal = .ok (.error (.oneLacks i)) ↔
        belongsOver cases subject (fun c => !predicate c) .particular = .ok (.ok (.oneHas i))) ∧
      ∀ n, belongsOver cases subject predicate .particular = .ok (.error (.noneHas n)) ↔
        belongsOver cases subject (fun c => !predicate c) .universal = .ok (.ok (.allHave n)) := by
  simp only [belongsOver, Bool.not_not]
  split
  · cases cases.findIdx? (fun c => subject c && !predicate c) <;>
      cases cases.findIdx? (fun c => subject c && predicate c) <;> simp
  · simp

/-! ## The table of virtues and vices -/

/-- Ἄκρον: which of the two extremes a vice occupies in a character triad. -/
inductive Extreme where
  /-- Ὑπερβολή. -/
  | excess
  /-- Ἔλλειψις. -/
  | deficiency
  deriving DecidableEq, Fintype

/-- The opposed extreme (Β.8 1108b11-15). -/
-- ethica:begin extremeOpposite
def Extreme.opposite : Extreme → Extreme
  | .excess => .deficiency
  | .deficiency => .excess
-- ethica:end extremeOpposite

/-- Taking the opposite extreme is a fixed-point-free involution. -/
theorem extreme_opposite_involution :
    (∀ e : Extreme, e.opposite.opposite = e) ∧ ∀ e : Extreme, e.opposite ≠ e := by
  decide

/-- Διαφοραὶ διαθέσεως: whether a disposition in a triad is the mean or a vice at an extreme. -/
inductive DispositionDifferentiae where
  /-- Μεσότης. -/
  | mean
  /-- Κακία at an extreme. -/
  | vice (e : Extreme)
  deriving DecidableEq, Fintype

/-- Διάθεσις: one of the three dispositions of a character triad (Β.8 1108b11-13). -/
inductive Disposition where
  /-- Μέσον. -/
  | mean
  /-- Ὑπερβολή. -/
  | excess
  /-- Ἔλλειψις. -/
  | deficiency
  deriving DecidableEq, Fintype

/-- The disposition determined by its differentiae. -/
-- ethica:begin disposition
def disposition : DispositionDifferentiae → Disposition
  | .mean => .mean
  | .vice .excess => .excess
  | .vice .deficiency => .deficiency
-- ethica:end disposition

/-- The differentiae of a disposition, written independently of `disposition`. -/
def Disposition.differentiae : Disposition → DispositionDifferentiae
  | .mean => .mean
  | .excess => .vice .excess
  | .deficiency => .vice .deficiency

/-- The two maps are inverse, and there are exactly three dispositions. -/
theorem disposition_division :
    (∀ d, (disposition d).differentiae = d) ∧ (∀ s, disposition s.differentiae = s) ∧
      Fintype.card Disposition = 3 := by
  decide

/-- Δυάδος θέσις: the two positions of justice's dyad (Ε.5 1133b32-1134a1). -/
inductive DyadPosition where
  /-- Μέσου (justice). -/
  | ofMean
  /-- Τῶν ἄκρων (injustice). -/
  | ofExtremes
  deriving DecidableEq, Fintype

/-- Θέσις διαγραφῆς: a state's position in either a triad or justice's dyad. -/
inductive TablePosition where
  /-- A disposition in a triad. -/
  | triad (d : Disposition)
  /-- A member of justice's dyad. -/
  | dyad (p : DyadPosition)
  deriving DecidableEq, Fintype

/-- Whether a table position is praiseworthy (triad mean or justice). -/
-- ethica:begin positionPraiseworthy
def TablePosition.praiseworthy : TablePosition → Bool
  | .triad .mean => true
  | .triad .excess => false
  | .triad .deficiency => false
  | .dyad .ofMean => true
  | .dyad .ofExtremes => false
-- ethica:end positionPraiseworthy

/-- Provenance of a state's name in `ethica::διαγραφή` (`Ὀνομασία`). -/
inductive NamingKind where
  /-- Ὠνομασμένη: established abstract noun in the text. -/
  | named
  /-- Ὀνοματοποιηθεῖσα: coined or provisional name supplied by Aristotle. -/
  | coined
  /-- Τοῦ παραδείγματος: abstract noun supplied by the model where EN names only the persons. -/
  | modelSupplied
  /-- Ἀνώνυμος: left unnamed. -/
  | unnamed
  deriving DecidableEq, Fintype

/-- Whether a naming provenance carries a string label (`Ὀνομασία::ὄνομα`). -/
-- ethica:begin namingHasLabel
def NamingKind.hasLabel : NamingKind → Bool
  | .named => true
  | .coined => true
  | .modelSupplied => true
  | .unnamed => false
-- ethica:end namingHasLabel

/-- Whether the abstract noun itself occurs in the NE (`Ὀνομασία::ἀριστοτελικὸν_ὄνομα`). -/
-- ethica:begin namingHasAristotelianName
def NamingKind.hasAristotelianName : NamingKind → Bool
  | .named => true
  | .coined => true
  | .modelSupplied => false
  | .unnamed => false
-- ethica:end namingHasAristotelianName

/-- The ten triads of EN II.7 in text order, including the unnamed small-honour row. -/
inductive Triad where
  /-- Ἀνδρεία. -/
  | courage
  /-- Σωφροσύνη. -/
  | temperance
  /-- Ἐλευθεριότης. -/
  | liberality
  /-- Μεγαλοπρέπεια. -/
  | magnificence
  /-- Μεγαλοψυχία. -/
  | magnanimity
  /-- Περὶ μικρὰν τιμήν (unnamed mean, Β.7 1107b29-30). -/
  | smallHonour
  /-- Πρᾳότης. -/
  | mildness
  /-- Ἀλήθεια. -/
  | truthfulness
  /-- Εὐτραπελία. -/
  | wittiness
  /-- Φιλία. -/
  | friendliness
  deriving DecidableEq, Fintype

/-- Which extreme EN II.8 / IV.1-8 names as more opposed to the mean of each triad. -/
-- ethica:begin moreOpposed
def Triad.moreOpposed : Triad → Option Extreme
  | .courage => some .deficiency
  | .temperance => some .excess
  | .liberality => some .deficiency
  | .magnificence => none
  | .magnanimity => some .deficiency
  | .smallHonour => none
  | .mildness => some .excess
  | .truthfulness => some .excess
  | .wittiness => none
  | .friendliness => none
-- ethica:end moreOpposed

/-- Whether a triad carries a second, unnamed excess (Β.7 1107b1). -/
-- ethica:begin hasUnnamedExcess
def Triad.hasUnnamedExcess : Triad → Bool
  | .courage => true
  | .temperance => false
  | .liberality => false
  | .magnificence => false
  | .magnanimity => false
  | .smallHonour => false
  | .mildness => false
  | .truthfulness => false
  | .wittiness => false
  | .friendliness => false
-- ethica:end hasUnnamedExcess

/-- Ἠθικὴ ἕξις: all thirty-three character states in the II.7 / V.5 table. -/
inductive CharacterState where
  /-- A disposition of one of the ten triads. -/
  | triad (t : Triad) (d : Disposition)
  /-- Courage's unnamed excess of fearlessness (Β.7 1107b1). -/
  | fearlessnessExcess
  /-- Justice (Ε.5 1133b32-33). -/
  | justice
  /-- Injustice (Ε.5 1134a1). -/
  | injustice
  deriving DecidableEq, Fintype

/-- Naming provenance of each state, in the order of `ΠΑΣΑΙ_ΑΙ_ΕΞΕΙΣ`. -/
-- ethica:begin stateNaming
def CharacterState.naming : CharacterState → NamingKind
  | .triad .courage .mean => .named
  | .triad .courage .excess => .named
  | .fearlessnessExcess => .unnamed
  | .triad .courage .deficiency => .named
  | .triad .temperance .mean => .named
  | .triad .temperance .excess => .named
  | .triad .temperance .deficiency => .coined
  | .triad .liberality .mean => .named
  | .triad .liberality .excess => .named
  | .triad .liberality .deficiency => .named
  | .triad .magnificence .mean => .named
  | .triad .magnificence .excess => .named
  | .triad .magnificence .deficiency => .named
  | .triad .magnanimity .mean => .named
  | .triad .magnanimity .excess => .named
  | .triad .magnanimity .deficiency => .named
  | .triad .smallHonour .mean => .unnamed
  | .triad .smallHonour .excess => .named
  | .triad .smallHonour .deficiency => .coined
  | .triad .mildness .mean => .coined
  | .triad .mildness .excess => .coined
  | .triad .mildness .deficiency => .coined
  | .triad .truthfulness .mean => .coined
  | .triad .truthfulness .excess => .named
  | .triad .truthfulness .deficiency => .named
  | .triad .wittiness .mean => .named
  | .triad .wittiness .excess => .named
  | .triad .wittiness .deficiency => .named
  | .triad .friendliness .mean => .coined
  | .triad .friendliness .excess => .modelSupplied
  | .triad .friendliness .deficiency => .modelSupplied
  | .justice => .named
  | .injustice => .named
-- ethica:end stateNaming

/-- Table position of each state, in the order of `ΠΑΣΑΙ_ΑΙ_ΕΞΕΙΣ`. -/
-- ethica:begin statePosition
def CharacterState.position : CharacterState → TablePosition
  | .triad .courage .mean => .triad .mean
  | .triad .courage .excess => .triad .excess
  | .fearlessnessExcess => .triad .excess
  | .triad .courage .deficiency => .triad .deficiency
  | .triad .temperance .mean => .triad .mean
  | .triad .temperance .excess => .triad .excess
  | .triad .temperance .deficiency => .triad .deficiency
  | .triad .liberality .mean => .triad .mean
  | .triad .liberality .excess => .triad .excess
  | .triad .liberality .deficiency => .triad .deficiency
  | .triad .magnificence .mean => .triad .mean
  | .triad .magnificence .excess => .triad .excess
  | .triad .magnificence .deficiency => .triad .deficiency
  | .triad .magnanimity .mean => .triad .mean
  | .triad .magnanimity .excess => .triad .excess
  | .triad .magnanimity .deficiency => .triad .deficiency
  | .triad .smallHonour .mean => .triad .mean
  | .triad .smallHonour .excess => .triad .excess
  | .triad .smallHonour .deficiency => .triad .deficiency
  | .triad .mildness .mean => .triad .mean
  | .triad .mildness .excess => .triad .excess
  | .triad .mildness .deficiency => .triad .deficiency
  | .triad .truthfulness .mean => .triad .mean
  | .triad .truthfulness .excess => .triad .excess
  | .triad .truthfulness .deficiency => .triad .deficiency
  | .triad .wittiness .mean => .triad .mean
  | .triad .wittiness .excess => .triad .excess
  | .triad .wittiness .deficiency => .triad .deficiency
  | .triad .friendliness .mean => .triad .mean
  | .triad .friendliness .excess => .triad .excess
  | .triad .friendliness .deficiency => .triad .deficiency
  | .justice => .dyad .ofMean
  | .injustice => .dyad .ofExtremes
-- ethica:end statePosition

/-- Whether each state belongs to `ΩΝΟΜΑΣΜΕΝΑΙ_ΕΞΕΙΣ` (the 29 states of the ten named-mean rows). -/
-- ethica:begin inNamedCatalogue
def CharacterState.inNamedCatalogue : CharacterState → Bool
  | .triad .courage .mean => true
  | .triad .courage .excess => true
  | .fearlessnessExcess => false
  | .triad .courage .deficiency => true
  | .triad .temperance .mean => true
  | .triad .temperance .excess => true
  | .triad .temperance .deficiency => true
  | .triad .liberality .mean => true
  | .triad .liberality .excess => true
  | .triad .liberality .deficiency => true
  | .triad .magnificence .mean => true
  | .triad .magnificence .excess => true
  | .triad .magnificence .deficiency => true
  | .triad .magnanimity .mean => true
  | .triad .magnanimity .excess => true
  | .triad .magnanimity .deficiency => true
  | .triad .smallHonour .mean => false
  | .triad .smallHonour .excess => false
  | .triad .smallHonour .deficiency => false
  | .triad .mildness .mean => true
  | .triad .mildness .excess => true
  | .triad .mildness .deficiency => true
  | .triad .truthfulness .mean => true
  | .triad .truthfulness .excess => true
  | .triad .truthfulness .deficiency => true
  | .triad .wittiness .mean => true
  | .triad .wittiness .excess => true
  | .triad .wittiness .deficiency => true
  | .triad .friendliness .mean => true
  | .triad .friendliness .excess => true
  | .triad .friendliness .deficiency => true
  | .justice => true
  | .injustice => true
-- ethica:end inNamedCatalogue

/-- There are ten triads and thirty-three character states in all. -/
theorem table_cardinalities :
    Fintype.card Triad = 10 ∧ Fintype.card CharacterState = 33 := by
  decide

/-- Exactly two states in the table are left unnamed: the small-honour mean and courage's
excess of fearlessness (Β.7 1107b1, 1107b29-30). -/
theorem unnamed_states_exact :
    ∀ s : CharacterState,
      s.naming = .unnamed ↔ s = .triad .smallHonour .mean ∨ s = .fearlessnessExcess := by
  decide

/-- Only courage carries a second, unnamed excess (Β.7 1107b1). -/
theorem unnamed_excess_only_courage :
    ∀ t : Triad, t.hasUnnamedExcess = true ↔ t = .courage := by
  decide

/-- Only the two extremes of friendliness use model-supplied abstract nouns where the NE names
only the persons (Β.7 1108a28-30, Δ.6 1127a7-10). -/
theorem model_supplied_only_friendliness_extremes :
    ∀ s : CharacterState,
      s.naming = .modelSupplied ↔
        s = .triad .friendliness .excess ∨ s = .triad .friendliness .deficiency := by
  decide

/-- Exact provenance counts across all thirty-three states: 22 named, 7 coined, 2 model-supplied,
and 2 unnamed. -/
theorem naming_counts :
    (Finset.univ.filter fun s : CharacterState => s.naming = .named).card = 22 ∧
      (Finset.univ.filter fun s : CharacterState => s.naming = .coined).card = 7 ∧
      (Finset.univ.filter fun s : CharacterState => s.naming = .modelSupplied).card = 2 ∧
      (Finset.univ.filter fun s : CharacterState => s.naming = .unnamed).card = 2 := by
  decide

/-- Every Aristotelian name carries a label, and `modelSupplied` separates labels from abstract
nouns attested in the NE. -/
theorem aristotelian_name_strictly_stronger_than_label :
    (∀ k : NamingKind, k.hasAristotelianName = true → k.hasLabel = true) ∧
      ∀ k : NamingKind,
        (k.hasLabel = true ∧ k.hasAristotelianName = false) ↔ k = .modelSupplied := by
  decide

/-- In EN II.8 / IV.1-8, deficiency is more opposed in three triads, excess in three, and neither
is singled out in four; every triad with an unnamed mean leaves `moreOpposed` open. -/
theorem more_opposed_structure :
    (Finset.univ.filter fun t : Triad => t.moreOpposed = some .deficiency).card = 3 ∧
      (Finset.univ.filter fun t : Triad => t.moreOpposed = some .excess).card = 3 ∧
      (Finset.univ.filter fun t : Triad => t.moreOpposed = none).card = 4 ∧
      ∀ t : Triad, (CharacterState.triad t .mean).naming = .unnamed → t.moreOpposed = none := by
  decide

/-- `inNamedCatalogue` selects the exact twenty-nine states of the ten named-mean rows (every
state except `fearlessnessExcess` and the `smallHonour` triad); every selected state has a
label, while the two `smallHonour` extremes are labeled outside that catalogue. -/
theorem named_catalogue_exact :
    (Finset.univ.filter fun s : CharacterState => s.inNamedCatalogue = true).card = 29 ∧
      (∀ s : CharacterState,
        s.inNamedCatalogue = true ↔
          s ≠ .fearlessnessExcess ∧ ∀ d : Disposition, s ≠ .triad .smallHonour d) ∧
      (∀ s : CharacterState, s.inNamedCatalogue = true → s.naming.hasLabel = true) ∧
      (∀ s : CharacterState,
        (s.inNamedCatalogue = false ∧ s.naming.hasLabel = true) ↔
          s = .triad .smallHonour .excess ∨ s = .triad .smallHonour .deficiency) := by
  decide

/-- Only justice and injustice occupy dyad positions (Ε.5 1133b32-1134a1), and the
praiseworthy states are precisely justice and the ten triad means (eleven in all). -/
theorem dyad_and_means :
    (∀ s : CharacterState, (∃ p, s.position = .dyad p) ↔ s = .justice ∨ s = .injustice) ∧
      (∀ s : CharacterState,
        s.position.praiseworthy = true ↔ s = .justice ∨ ∃ t : Triad, s = .triad t .mean) ∧
      (Finset.univ.filter fun s : CharacterState => s.position.praiseworthy = true).card = 11 := by
  decide

/-! ## Voluntariness, deliberation, and harms -/

/-- Διαφοραὶ ἑκουσίου: origin, knowledge of particulars, coercive mix, and regret (Γ.1). -/
inductive VoluntaryDifferentiae where
  /-- Origin external, agent contributing nothing (Γ.1 1110a1-3). -/
  | external
  /-- Origin internal, knowing particulars; `mixed`: chosen under fear of greater evils. -/
  | internalKnowing (mixed : Bool)
  /-- Origin internal, through ignorance of particulars; `withRegret`: painful and regretted. -/
  | internalThroughIgnorance (withRegret : Bool)
  deriving DecidableEq, Fintype

/-- Ἑκουσίου εἶδος: the five kinds of act in EN III.1 exposition order (1110a1-1111a24). -/
inductive VoluntaryKind where
  /-- Βίαιον (by force, external origin, Γ.1 1110a1-3). -/
  | byForce
  /-- Μικτόν (voluntary at the time of action, involuntary in the abstract, Γ.1 1110a4-19). -/
  | mixed
  /-- Ἀκούσιον διʼ ἄγνοιαν (through ignorance, with pain and regret, Γ.1 1110b18-22). -/
  | throughIgnorance
  /-- Οὐχ ἑκούσιον (through ignorance, without regret, Γ.1 1110b22-24). -/
  | nonVoluntary
  /-- Ἑκούσιον (unqualified, Γ.1 1111a22-24). -/
  | voluntary
  deriving DecidableEq, Fintype

/-- The kind of act determined by its III.1 differentiae, in III.1 exposition order. -/
-- ethica:begin voluntary
def voluntary : VoluntaryDifferentiae → VoluntaryKind
  | .external => .byForce
  | .internalKnowing true => .mixed
  | .internalThroughIgnorance true => .throughIgnorance
  | .internalThroughIgnorance false => .nonVoluntary
  | .internalKnowing false => .voluntary
-- ethica:end voluntary

/-- The differentiae of a voluntary kind, written independently of `voluntary`. -/
def VoluntaryKind.differentiae : VoluntaryKind → VoluntaryDifferentiae
  | .byForce => .external
  | .mixed => .internalKnowing true
  | .throughIgnorance => .internalThroughIgnorance true
  | .nonVoluntary => .internalThroughIgnorance false
  | .voluntary => .internalKnowing false

/-- The two maps are inverse, and there are exactly five kinds. -/
theorem voluntary_division :
    (∀ d, (voluntary d).differentiae = d) ∧ (∀ k, voluntary k.differentiae = k) ∧
      Fintype.card VoluntaryKind = 5 := by
  decide

/-- Whether the act is voluntary at the time of action (`ἑκούσιον_ὅτε_πράττει`, Γ.1 1110a14-18). -/
-- ethica:begin voluntaryAtTime
def VoluntaryKind.voluntaryAtTime : VoluntaryKind → Bool
  | .byForce => false
  | .mixed => true
  | .throughIgnorance => false
  | .nonVoluntary => false
  | .voluntary => true
-- ethica:end voluntaryAtTime

/-- Whether the act is voluntary without qualification (`ἑκούσιον_ἁπλῶς`, Γ.1 1110b4-5). -/
-- ethica:begin voluntaryUnqualified
def VoluntaryKind.voluntaryUnqualified : VoluntaryKind → Bool
  | .byForce => false
  | .mixed => false
  | .throughIgnorance => false
  | .nonVoluntary => false
  | .voluntary => true
-- ethica:end voluntaryUnqualified

/-- Whether the act is involuntary (`ἀκούσιον`, Γ.1 1109b35-1110a1, 1110b18-19). -/
-- ethica:begin involuntary
def VoluntaryKind.involuntary : VoluntaryKind → Bool
  | .byForce => true
  | .mixed => false
  | .throughIgnorance => true
  | .nonVoluntary => false
  | .voluntary => false
-- ethica:end involuntary

/-- Whether the origin of action lies in the agent (`ἀρχὴ_ἐν_αὐτῷ`, Γ.1 1110a1-3, 1110a15-17). -/
-- ethica:begin originInternal
def VoluntaryKind.originInternal : VoluntaryKind → Bool
  | .byForce => false
  | .mixed => true
  | .throughIgnorance => true
  | .nonVoluntary => true
  | .voluntary => true
-- ethica:end originInternal

/-- At the time of action, `voluntaryAtTime`, `involuntary`, and `nonVoluntary` form an exact
pairwise-disjoint trichotomy over all five kinds (Γ.1 1110b18-24). -/
theorem voluntary_trichotomy :
    ∀ k : VoluntaryKind,
      (k.voluntaryAtTime = true ∨ k.involuntary = true ∨ k = .nonVoluntary) ∧
        ¬(k.voluntaryAtTime = true ∧ k.involuntary = true) ∧
        ¬(k.voluntaryAtTime = true ∧ k = .nonVoluntary) ∧
        ¬(k.involuntary = true ∧ k = .nonVoluntary) := by
  decide

/-- Every unqualified voluntary act is voluntary at the time of action, and `.mixed` is the unique
kind that is voluntary when done yet not voluntary unqualified (Γ.1 1110a11-19, 1110b4-5). -/
theorem mixed_separates_unqualified_from_at_time :
    (∀ k : VoluntaryKind, k.voluntaryUnqualified = true → k.voluntaryAtTime = true) ∧
      ∀ k : VoluntaryKind,
        (k.voluntaryAtTime = true ∧ k.voluntaryUnqualified = false) ↔ k = .mixed := by
  decide

/-- Among acts done through ignorance of particulars, regret is necessary and sufficient for
involuntariness, separating `.throughIgnorance` from `.nonVoluntary` (Γ.1 1110b18-24). -/
theorem regret_splits_ignorance :
    ∀ r : Bool,
      (voluntary (.internalThroughIgnorance r)).involuntary = true ↔ r = true := by
  decide

/-- Force is the unique kind whose origin is external, and it is involuntary (Γ.1 1110a1-3). -/
theorem force_unique_external_origin :
    (∀ k : VoluntaryKind, k.originInternal = false ↔ k = .byForce) ∧
      VoluntaryKind.byForce.involuntary = true := by
  decide

/-- Προβούλευσις: whether prior deliberation preceded the act (Γ.2 1112a15, Ε.8 1135b10-11). -/
inductive Deliberation where
  /-- Προβεβουλευμένον. -/
  | deliberated
  /-- Ἀπροβούλευτον. -/
  | unpremeditated
  deriving DecidableEq, Fintype

/-- Διαφοραὶ βλάβης: ignorance (contrary to expectation or not) or voluntary conduct (without or
with choice), Ε.8 1135a20-33, 1135b11-25. -/
inductive HarmDifferentiae where
  /-- Μετʼ ἀγνοίας; `unexpected`: παραλόγως. -/
  | withIgnorance (unexpected : Bool)
  /-- Ἑκουσίως (internal origin, knowing particulars, not forced); `fromChoice`: κατὰ προαίρεσιν. -/
  | voluntary (fromChoice : Bool)
  deriving DecidableEq, Fintype

/-- Βλάβη: the four cases of EN V.8's three kinds of harm in associations (Ε.8 1135b11-25). -/
inductive Harm where
  /-- Ἀτύχημα (misfortune). -/
  | misfortune
  /-- Ἁμάρτημα (mistake). -/
  | mistake
  /-- Ἀδίκημα (voluntary unjust act without choice). -/
  | unjustAct
  /-- Ἐκ προαιρέσεως (unjust act from choice). -/
  | fromChoice
  deriving DecidableEq, Fintype

/-- The harm determined by its V.8 differentiae. -/
-- ethica:begin harm
def harm : HarmDifferentiae → Harm
  | .withIgnorance true => .misfortune
  | .withIgnorance false => .mistake
  | .voluntary false => .unjustAct
  | .voluntary true => .fromChoice
-- ethica:end harm

/-- The differentiae of a harm, written independently of `harm`. -/
def Harm.differentiae : Harm → HarmDifferentiae
  | .misfortune => .withIgnorance true
  | .mistake => .withIgnorance false
  | .unjustAct => .voluntary false
  | .fromChoice => .voluntary true

/-- The two maps are inverse, and there are four harm cases. -/
theorem harm_division :
    (∀ d, (harm d).differentiae = d) ∧ (∀ h, harm h.differentiae = h) ∧
      Fintype.card Harm = 4 := by
  decide

/-- Whether the harm is an unjust act (`ἀδίκημα`, Ε.8 1135a19-28, 1135b19-25). -/
-- ethica:begin harmIsUnjustAct
def Harm.isUnjustAct : Harm → Bool
  | .misfortune => false
  | .mistake => false
  | .unjustAct => true
  | .fromChoice => true
-- ethica:end harmIsUnjustAct

/-- Whether the harm marks the agent as unjust and wicked (`ἄδικος_ὁ_πράττων`, Ε.8 1135b22-25). -/
-- ethica:begin harmMarksUnjust
def Harm.marksUnjust : Harm → Bool
  | .misfortune => false
  | .mistake => false
  | .unjustAct => false
  | .fromChoice => true
-- ethica:end harmMarksUnjust

/-- Mirrors `Βλάβη::ἐξ_ἑκουσίου`: classifies a voluntary harm from its III.1 kind, prior
deliberation, and independent abiding-by-choice premise. Non-voluntary and forced acts return
`none` (Ε.8 1135a26-28), and the weak akratic (`deliberated` with `abides = false`, Η.7
1150b19-21, Η.8 1151a10) returns `some .unjustAct`, not `some .fromChoice`. -/
-- ethica:begin voluntaryHarm
def voluntaryHarm : VoluntaryKind × Deliberation × Bool → Option Harm
  | (.byForce, .deliberated, false) => none
  | (.byForce, .deliberated, true) => none
  | (.byForce, .unpremeditated, false) => none
  | (.byForce, .unpremeditated, true) => none
  | (.mixed, .deliberated, false) => some .unjustAct
  | (.mixed, .deliberated, true) => some .fromChoice
  | (.mixed, .unpremeditated, false) => some .unjustAct
  | (.mixed, .unpremeditated, true) => some .unjustAct
  | (.throughIgnorance, .deliberated, false) => none
  | (.throughIgnorance, .deliberated, true) => none
  | (.throughIgnorance, .unpremeditated, false) => none
  | (.throughIgnorance, .unpremeditated, true) => none
  | (.nonVoluntary, .deliberated, false) => none
  | (.nonVoluntary, .deliberated, true) => none
  | (.nonVoluntary, .unpremeditated, false) => none
  | (.nonVoluntary, .unpremeditated, true) => none
  | (.voluntary, .deliberated, false) => some .unjustAct
  | (.voluntary, .deliberated, true) => some .fromChoice
  | (.voluntary, .unpremeditated, false) => some .unjustAct
  | (.voluntary, .unpremeditated, true) => some .unjustAct
-- ethica:end voluntaryHarm

/-- Every harm that marks the agent unjust is an unjust act, and `.unjustAct` (voluntary without
choice) strictly separates the two (Ε.8 1135b19-25). -/
theorem unjust_agent_implies_unjust_act :
    (∀ h : Harm, h.marksUnjust = true → h.isUnjustAct = true) ∧
      ∀ h : Harm, (h.isUnjustAct = true ∧ h.marksUnjust = false) ↔ h = .unjustAct := by
  decide

/-- In V.8's harm division, acting voluntarily (not merely knowingly) is necessary and sufficient
for an unjust act, and acting voluntarily from choice is necessary and sufficient for marking the
agent unjust (Ε.8 1135a15-28, 1135b19-25). -/
theorem harm_voluntariness_and_choice :
    ∀ h : Harm,
      (h.isUnjustAct = true ↔ ∃ c, h.differentiae = .voluntary c) ∧
        (h.marksUnjust = true ↔ h.differentiae = .voluntary true) := by
  decide

/-- Exact characterization of `voluntaryHarm`: forced acts (such as the grabbed hand, Ε.8
1135a26-28) and non-voluntary/ignorance acts never produce a voluntary unjust act; the weak
akratic (deliberated without abiding by choice, Η.7 1150b19-21, Η.8 1151a10) yields `.unjustAct`,
not `.fromChoice`; and `.fromChoice` requires voluntariness at the time of action, prior
deliberation, and abiding by choice together. -/
theorem voluntary_harm_force_and_acrasia :
    (∀ d a, voluntaryHarm (.byForce, d, a) = none) ∧
      (∀ k : VoluntaryKind,
        k.voluntaryAtTime = true →
          voluntaryHarm (k, .deliberated, false) = some .unjustAct ∧
            Harm.unjustAct.marksUnjust = false) ∧
      ∀ k d a,
        (voluntaryHarm (k, d, a) = none ↔ k.voluntaryAtTime = false) ∧
          (voluntaryHarm (k, d, a) = some .fromChoice ↔
            k.voluntaryAtTime = true ∧ d = .deliberated ∧ a = true) := by
  decide

/-! ## Friendship species and conditions -/

/-- Φιλητόν: the three objects of love in Θ.2 1155b18-19 order. -/
inductive Lovable where
  /-- Ἀγαθόν. -/
  | good
  /-- Ἡδύ. -/
  | pleasant
  /-- Χρήσιμον. -/
  | useful
  deriving DecidableEq, Fintype

/-- Whether the lovable is loved as an end (`ὡς_τέλος`, Θ.2 1155b19-21). -/
-- ethica:begin lovableAsEnd
def Lovable.asEnd : Lovable → Bool
  | .good => true
  | .pleasant => true
  | .useful => false
-- ethica:end lovableAsEnd

/-- Φιλίας εἶδος: the three species of friendship in Θ.2 1155b18-19 order. -/
inductive FriendshipKind where
  /-- Τελεία. -/
  | perfect
  /-- Διʼ ἡδονήν. -/
  | pleasure
  /-- Διὰ τὸ χρήσιμον. -/
  | utility
  deriving DecidableEq, Fintype

/-- The species of friendship determined by its lovable. -/
-- ethica:begin friendship
def friendship : Lovable → FriendshipKind
  | .good => .perfect
  | .pleasant => .pleasure
  | .useful => .utility
-- ethica:end friendship

/-- The lovable of a friendship species, written independently of `friendship`. -/
def FriendshipKind.differentiae : FriendshipKind → Lovable
  | .perfect => .good
  | .pleasure => .pleasant
  | .utility => .useful

/-- The two maps are inverse, and there are three species of friendship (Θ.3 1156a7-8). -/
theorem friendship_division :
    (∀ l, (friendship l).differentiae = l) ∧ (∀ f, friendship f.differentiae = f) ∧
      Fintype.card FriendshipKind = 3 := by
  decide

/-- Whether the friendship loves the friend per se (`καθ_αὑτό`, Θ.3 1156b7-11). -/
-- ethica:begin friendshipPerSe
def FriendshipKind.perSe : FriendshipKind → Bool
  | .perfect => true
  | .pleasure => false
  | .utility => false
-- ethica:end friendshipPerSe

/-- Whether the friendship is incidental (`κατὰ_συμβεβηκός`, Θ.3 1156a16-17). -/
-- ethica:begin friendshipIncidental
def FriendshipKind.incidental : FriendshipKind → Bool
  | .perfect => false
  | .pleasure => true
  | .utility => true
-- ethica:end friendshipIncidental

/-- Whether the friendship is enduring (`μόνιμος`, Θ.3 1156a19-20, 1156b17-18). -/
-- ethica:begin friendshipEnduring
def FriendshipKind.enduring : FriendshipKind → Bool
  | .perfect => true
  | .pleasure => false
  | .utility => false
-- ethica:end friendshipEnduring

/-- Whether the friendship necessarily includes a lovable (`ὑπάρχει_φιλητόν`, Θ.3 1156b13-19). -/
-- ethica:begin friendshipHasLovable
def friendshipHasLovable : FriendshipKind × Lovable → Bool
  | (.perfect, .good) => true
  | (.perfect, .pleasant) => true
  | (.perfect, .useful) => true
  | (.pleasure, .good) => false
  | (.pleasure, .pleasant) => true
  | (.pleasure, .useful) => false
  | (.utility, .good) => false
  | (.utility, .pleasant) => false
  | (.utility, .useful) => true
-- ethica:end friendshipHasLovable

/-- Utility is the unique lovable not loved as an end (Θ.2 1155b19-21). -/
theorem useful_only_instrument :
    ∀ l : Lovable, l.asEnd = false ↔ l = .useful := by
  decide

/-- Per se and incidental partition the three species, and perfect friendship is the unique
species that is per se and enduring (Θ.3 1156a16-21, 1156b7-18). -/
theorem perfect_unique_per_se_and_enduring :
    (∀ f : FriendshipKind, f.perSe = !f.incidental) ∧
      (∀ f : FriendshipKind, f.perSe = true ↔ f = .perfect) ∧
      ∀ f : FriendshipKind, f.enduring = true ↔ f = .perfect := by
  decide

/-- Over all nine pairs, a species necessarily includes a lovable exactly when it is perfect
friendship or the lovable is its own defining lovable (Θ.3 1156a27-30, 1156b13-19). -/
theorem perfect_subsumes_all_lovables :
    (∀ f : FriendshipKind, ∀ l : Lovable,
      friendshipHasLovable (f, l) = true ↔ f = .perfect ∨ l = f.differentiae) ∧
      ∀ f : FriendshipKind, (∀ l : Lovable, friendshipHasLovable (f, l) = true) ↔ f = .perfect := by
  decide

/-- Διαφοραὶ σχέσεως: goodwill, reciprocity, and mutual recognition (Θ.2 1155b27-1156a5). -/
inductive RelationDifferentiae where
  /-- No goodwill for the other's sake (inanimate objects, Θ.2 1155b27-31, or self-interested
  wishing of benefit to a person, Ι.5 1167a15-18). -/
  | noGoodwill
  /-- Unilateral goodwill, not reciprocated. -/
  | unilateralGoodwill
  /-- Reciprocal goodwill; `notHidden`: mutually recognized (μὴ λανθάνουσα). -/
  | reciprocal (notHidden : Bool)
  deriving DecidableEq, Fintype

/-- Σχέσις φιλίας: the four stages of Θ.2 1155b27-1156a5 in text order. -/
inductive RelationKind where
  /-- Φίλησις (affection without goodwill for the other's sake). -/
  | fondness
  /-- Εὔνοια (unilateral goodwill). -/
  | goodwill
  /-- Εὔνοια λανθάνουσα (hidden reciprocal goodwill). -/
  | hiddenGoodwill
  /-- Φιλία (reciprocal, mutually recognized goodwill). -/
  | friendship
  deriving DecidableEq, Fintype

/-- The relation stage determined by its Θ.2 differentiae. -/
-- ethica:begin relation
def relation : RelationDifferentiae → RelationKind
  | .noGoodwill => .fondness
  | .unilateralGoodwill => .goodwill
  | .reciprocal false => .hiddenGoodwill
  | .reciprocal true => .friendship
-- ethica:end relation

/-- The differentiae of a relation stage, written independently of `relation`. -/
def RelationKind.differentiae : RelationKind → RelationDifferentiae
  | .fondness => .noGoodwill
  | .goodwill => .unilateralGoodwill
  | .hiddenGoodwill => .reciprocal false
  | .friendship => .reciprocal true

/-- The two maps are inverse, and there are four relation stages. -/
theorem relation_division :
    (∀ d, (relation d).differentiae = d) ∧ (∀ r, relation r.differentiae = r) ∧
      Fintype.card RelationKind = 4 := by
  decide

/-- Whether the relation satisfies Θ.2's conditions for friendship (`ἐστὶ_φιλία`). -/
-- ethica:begin relationIsFriendship
def RelationKind.isFriendship : RelationKind → Bool
  | .fondness => false
  | .goodwill => false
  | .hiddenGoodwill => false
  | .friendship => true
-- ethica:end relationIsFriendship

/-- Friendship requires goodwill, reciprocity, and mutual recognition together; hidden reciprocal
goodwill is excluded (Θ.2 1155b33-1156a5). -/
theorem friendship_requires_all_three_conditions :
    (∀ r : RelationKind, r.isFriendship = true ↔ r.differentiae = .reciprocal true) ∧
      RelationKind.hiddenGoodwill.isFriendship = false := by
  decide

/-! ## Intellectual states -/

/-- Λόγον ἔχον μόριον: the two rational parts of the soul (Ζ.2 1139a6-15). -/
inductive RationalPart where
  /-- Ἐπιστημονικόν (what cannot be otherwise). -/
  | scientific
  /-- Λογιστικόν / δοξαστικόν (what can be otherwise). -/
  | calculative
  deriving DecidableEq, Fintype

/-- Ἐπιστημονικοῦ ἔργον: what the scientific part attains truth about (Ζ.3, Ζ.6, Ζ.7). -/
inductive ScientificWork where
  /-- Ἀποδεικτά (what follows by demonstration from principles). -/
  | demonstrable
  /-- Ἀρχαί (undemonstrable first principles of the demonstrable). -/
  | firstPrinciples
  /-- Ἀρχαὶ καὶ ἀποδεικτά (both principles and demonstrated truths of the most honourable things). -/
  | principlesAndDemonstrable
  deriving DecidableEq, Fintype

/-- Λογιστικοῦ ἔργον: making vs acting in what can be otherwise (Ζ.4-5). -/
inductive CalculativeWork where
  /-- Ποίησις (making). -/
  | making
  /-- Πρᾶξις (acting). -/
  | action
  deriving DecidableEq, Fintype

/-- Διαφοραὶ διανοίας: rational part and proper work (Ζ.2-7). -/
inductive IntellectualDifferentiae where
  /-- Ἐπιστημονικόν. -/
  | scientific (w : ScientificWork)
  /-- Λογιστικόν. -/
  | calculative (w : CalculativeWork)
  deriving DecidableEq, Fintype

/-- Διανοητικὴ ἕξις: the five truth-attaining states in Ζ.3 1139b16-17 order. -/
inductive IntellectualState where
  /-- Τέχνη. -/
  | craft
  /-- Ἐπιστήμη. -/
  | science
  /-- Φρόνησις. -/
  | practicalWisdom
  /-- Σοφία. -/
  | wisdom
  /-- Νοῦς. -/
  | comprehension
  deriving DecidableEq, Fintype

/-- The intellectual state determined by its Ζ.2-7 differentiae, in Ζ.3 1139b16-17 order. -/
-- ethica:begin intellectual
def intellectual : IntellectualDifferentiae → IntellectualState
  | .calculative .making => .craft
  | .scientific .demonstrable => .science
  | .calculative .action => .practicalWisdom
  | .scientific .principlesAndDemonstrable => .wisdom
  | .scientific .firstPrinciples => .comprehension
-- ethica:end intellectual

/-- The differentiae of an intellectual state, written independently of `intellectual`. -/
def IntellectualState.differentiae : IntellectualState → IntellectualDifferentiae
  | .craft => .calculative .making
  | .science => .scientific .demonstrable
  | .practicalWisdom => .calculative .action
  | .wisdom => .scientific .principlesAndDemonstrable
  | .comprehension => .scientific .firstPrinciples

/-- The two maps are inverse, and there are exactly five intellectual states (Ζ.3 1139b15-17). -/
theorem intellectual_division :
    (∀ d, (intellectual d).differentiae = d) ∧ (∀ s, intellectual s.differentiae = s) ∧
      Fintype.card IntellectualState = 5 := by
  decide

/-- The rational part to which each intellectual state belongs (`μόριον`, Ζ.2 1139a6-15). -/
-- ethica:begin intellectualPart
def IntellectualState.part : IntellectualState → RationalPart
  | .craft => .calculative
  | .science => .scientific
  | .practicalWisdom => .calculative
  | .wisdom => .scientific
  | .comprehension => .scientific
-- ethica:end intellectualPart

/-- Whether the state concerns what can be otherwise (`ἐνδέχεται_ἄλλως_ἔχειν`, Ζ.2 1139a6-12). -/
-- ethica:begin intellectualContingent
def IntellectualState.contingent : IntellectualState → Bool
  | .craft => true
  | .science => false
  | .practicalWisdom => true
  | .wisdom => false
  | .comprehension => false
-- ethica:end intellectualContingent

/-- Whether the state involves demonstration (`ἀποδεικτική`, Ζ.3 1139b31, Ζ.6 1141a1-2). -/
-- ethica:begin intellectualDemonstrative
def IntellectualState.demonstrative : IntellectualState → Bool
  | .craft => false
  | .science => true
  | .practicalWisdom => false
  | .wisdom => true
  | .comprehension => false
-- ethica:end intellectualDemonstrative

/-- Whether the state grasps the undemonstrable first principles of the demonstrable
(`τῶν_ἀρχῶν`, Ζ.6 1141a7-8, Ζ.7 1141a17-18). -/
-- ethica:begin intellectualOfFirstPrinciples
def IntellectualState.ofFirstPrinciples : IntellectualState → Bool
  | .craft => false
  | .science => false
  | .practicalWisdom => false
  | .wisdom => true
  | .comprehension => true
-- ethica:end intellectualOfFirstPrinciples

/-- Which rational part the state is the virtue of (`ἀρετὴ_μορίου`, Ζ.5 1140b24-28, Ζ.12
1144a1-3). -/
-- ethica:begin intellectualVirtueOfPart
def IntellectualState.virtueOfPart : IntellectualState → Option RationalPart
  | .craft => none
  | .science => none
  | .practicalWisdom => some .calculative
  | .wisdom => some .scientific
  | .comprehension => none
-- ethica:end intellectualVirtueOfPart

/-- The calculative states are precisely those concerning what can be otherwise (two states),
and the scientific states are those concerning what cannot be otherwise (three states, Ζ.2
1139a6-15). -/
theorem rational_parts_partition :
    (∀ s : IntellectualState, s.contingent = true ↔ s.part = .calculative) ∧
      (Finset.univ.filter fun s : IntellectualState => s.part = .scientific).card = 3 ∧
      (Finset.univ.filter fun s : IntellectualState => s.part = .calculative).card = 2 := by
  decide

/-- Wisdom is the unique state that combines demonstration and comprehension of first principles
(Ζ.6 1141a1-8, Ζ.7 1141a17-20, 1141b2-3); neither calculative state has either. -/
theorem wisdom_unites_comprehension_and_science :
    (∀ s : IntellectualState,
      (s.demonstrative = true ∧ s.ofFirstPrinciples = true) ↔ s = .wisdom) ∧
      ∀ s : IntellectualState,
        s.contingent = true → s.demonstrative = false ∧ s.ofFirstPrinciples = false := by
  decide

/-- Each of the two rational parts has a unique virtue among the five states: wisdom for the
scientific part and practical wisdom for the calculative part (Ζ.5 1140b24-28, Ζ.12 1144a1-3). -/
theorem each_rational_part_has_unique_virtue :
    (∀ s : IntellectualState, ∀ p : RationalPart, s.virtueOfPart = some p → s.part = p) ∧
      (∀ s : IntellectualState, s.virtueOfPart = some .scientific ↔ s = .wisdom) ∧
      ∀ s : IntellectualState, s.virtueOfPart = some .calculative ↔ s = .practicalWisdom := by
  decide

/-! ## Particular justice and transactions -/

/-- Πεδίον δικαίου: distributions vs transactions (Ε.2 1130b30-1131a1). -/
inductive JusticeDomain where
  /-- Διανομαί. -/
  | distributions
  /-- Συναλλάγματα. -/
  | transactions
  deriving DecidableEq, Fintype

/-- Ἀναλογία: geometric vs arithmetic proportion (Ε.3 1131b12-13, Ε.4 1132a1-2). -/
inductive Proportion where
  /-- Γεωμετρική. -/
  | geometric
  /-- Ἀριθμητική. -/
  | arithmetic
  deriving DecidableEq, Fintype

/-- Δικαιοσύνης εἶδος: the two species of particular justice in Ε.2 1130b30-1131a1 order. -/
inductive ParticularJustice where
  /-- Διανεμητικόν. -/
  | distributive
  /-- Διορθωτικόν. -/
  | corrective
  deriving DecidableEq, Fintype

/-- The species of particular justice determined by its domain. -/
-- ethica:begin particularJustice
def particularJustice : JusticeDomain → ParticularJustice
  | .distributions => .distributive
  | .transactions => .corrective
-- ethica:end particularJustice

/-- The domain of a species of particular justice, written independently. -/
def ParticularJustice.differentiae : ParticularJustice → JusticeDomain
  | .distributive => .distributions
  | .corrective => .transactions

/-- The two maps are inverse, and there are two species of particular justice. -/
theorem particular_justice_division :
    (∀ d, (particularJustice d).differentiae = d) ∧
      (∀ j, particularJustice j.differentiae = j) ∧
      Fintype.card ParticularJustice = 2 := by
  decide

/-- The proportion used by each species of particular justice (`ἀναλογία`, Ε.3-4). -/
-- ethica:begin justiceProportion
def ParticularJustice.proportion : ParticularJustice → Proportion
  | .distributive => .geometric
  | .corrective => .arithmetic
-- ethica:end justiceProportion

/-- Whether equality is measured according to worth (`κατ_ἀξίαν`, Ε.3 1131a25-26, Ε.4 1132a2-5). -/
-- ethica:begin justiceByWorth
def ParticularJustice.byWorth : ParticularJustice → Bool
  | .distributive => true
  | .corrective => false
-- ethica:end justiceByWorth

/-- `proportion` is injective (geometric for distributive, arithmetic for corrective), and
distributive justice alone measures equality according to worth (Ε.3-4). -/
theorem justice_proportion_and_worth :
    (∀ a b : ParticularJustice, a.proportion = b.proportion → a = b) ∧
      (∀ j : ParticularJustice, j.byWorth = true ↔ j = .distributive) ∧
      (∀ j : ParticularJustice, j.proportion = .geometric ↔ j.byWorth = true) := by
  decide

/-- Ἀκουσίου τρόπος: clandestine vs violent involuntary transactions (Ε.2 1131a5-9). -/
inductive InvoluntaryMode where
  /-- Λαθραῖον. -/
  | clandestine
  /-- Βίαιον. -/
  | violent
  deriving DecidableEq, Fintype

/-- Διαφοραὶ συναλλάγματος: voluntary vs involuntary (clandestine or violent), Ε.2 1131a1-9. -/
inductive TransactionDifferentiae where
  /-- Ἑκούσιον. -/
  | voluntary
  /-- Ἀκούσιον. -/
  | involuntary (m : InvoluntaryMode)
  deriving DecidableEq, Fintype

/-- Συνάλλαγμα: the three parts of transactions in Ε.2 1131a1-9 order. -/
inductive Transaction where
  /-- Ἑκούσιον. -/
  | voluntary
  /-- Λαθραῖον. -/
  | clandestine
  /-- Βίαιον. -/
  | violent
  deriving DecidableEq, Fintype

/-- The transaction kind determined by its Ε.2 differentiae. -/
-- ethica:begin transaction
def transaction : TransactionDifferentiae → Transaction
  | .voluntary => .voluntary
  | .involuntary .clandestine => .clandestine
  | .involuntary .violent => .violent
-- ethica:end transaction

/-- The differentiae of a transaction, written independently of `transaction`. -/
def Transaction.differentiae : Transaction → TransactionDifferentiae
  | .voluntary => .voluntary
  | .clandestine => .involuntary .clandestine
  | .violent => .involuntary .violent

/-- The two maps are inverse, and there are three transaction kinds (Ε.2 1131a1-9). -/
theorem transaction_division :
    (∀ d, (transaction d).differentiae = d) ∧ (∀ t, transaction t.differentiae = t) ∧
      Fintype.card Transaction = 3 := by
  decide

/-- Whether the transaction has a voluntary origin (`ἑκούσιον`, Ε.2 1131a2-5). -/
-- ethica:begin transactionVoluntary
def Transaction.isVoluntary : Transaction → Bool
  | .voluntary => true
  | .clandestine => false
  | .violent => false
-- ethica:end transactionVoluntary

/-- Exactly clandestine and violent transactions are involuntary (Ε.2 1131a5-9). -/
theorem involuntary_transactions_partition :
    ∀ t : Transaction, t.isVoluntary = false ↔ t = .clandestine ∨ t = .violent := by
  decide

/-- Mirrors `γεωμετρικῶς_ἀνάλογον`: four positive terms `a, b, c, d` satisfy `a : b = c : d`
when `a * d = b * c` (Ε.3 1131b5-12). -/
def geometricProportional (a b c d : ℕ+) : Prop :=
  a.val * d.val = b.val * c.val

/-- Aristotle's Ε.3 1131b5-10 geometric-proportion theorem: `a : b = c : d` yields alternando
(`a : c = b : d`) and whole-to-whole (`(a + c) : (b + d) = a : b`). -/
theorem geometric_alternando_and_whole (a b c d : ℕ+) (h : geometricProportional a b c d) :
    geometricProportional a c b d ∧
      geometricProportional ⟨a.val + c.val, Nat.add_pos_left a.property _⟩
        ⟨b.val + d.val, Nat.add_pos_left b.property _⟩ a b := by
  unfold geometricProportional at h ⊢
  refine ⟨?_, ?_⟩
  · simpa [Nat.mul_comm] using h
  · change (a.val + c.val) * b.val = (b.val + d.val) * a.val
    calc
      (a.val + c.val) * b.val = a.val * b.val + c.val * b.val := Nat.add_mul _ _ _
      _ = a.val * b.val + b.val * c.val := by rw [Nat.mul_comm c.val b.val]
      _ = a.val * b.val + a.val * d.val := by rw [← h]
      _ = b.val * a.val + d.val * a.val := by rw [Nat.mul_comm a.val b.val, Nat.mul_comm a.val d.val]
      _ = (b.val + d.val) * a.val := (Nat.add_mul _ _ _).symm

/-- Mirrors `ἀριθμητικὴ_ἐπανίσωσις`: exact integer bisection of `greater - lesser` when
`lesser ≤ greater` and the gap is even (Ε.4 1132a25-b6). -/
def arithmeticRestoration (greater lesser : Nat) : Option (Nat × Nat) :=
  if lesser ≤ greater ∧ (greater - lesser) % 2 = 0 then
    let transfer := (greater - lesser) / 2
    some (lesser + transfer, transfer)
  else none

/-- Aristotle's Ε.4 1132a32-b6 arithmetic-restoration theorem: taking `k` from one of two equal
holdings `m` and adding `k` to the other produces a difference of `2 * k`, and
`arithmeticRestoration` recovers `(m, k)` so subtracting `k` from `m + k` and adding `k` to
`m - k` restores both to `m`. -/
theorem arithmetic_restoration (m k : Nat) (hk : k ≤ m) :
    (m + k) - (m - k) = 2 * k ∧
      arithmeticRestoration (m + k) (m - k) = some (m, k) ∧
      (m + k) - k = m ∧ (m - k) + k = m := by
  have hdiff : (m + k) - (m - k) = 2 * k := by omega
  have hle : m - k ≤ m + k := by omega
  have heven : ((m + k) - (m - k)) % 2 = 0 := by omega
  have hdiv : ((m + k) - (m - k)) / 2 = k := by omega
  refine ⟨hdiff, ?_, by omega, by omega⟩
  unfold arithmeticRestoration
  simp only [hle, heven, and_self, ↓reduceIte, hdiv]
  have hsum : (m - k) + k = m := by omega
  rw [hsum]

/-! ## Household analogies of constitutions (Θ.7, Θ.10-11) -/

/-- `ΦιλίαςἸσότης`: whether a friendship is in superiority or in equality (Θ.7 1158b11-14,
Θ.11 1161a20-30). -/
inductive FriendshipEquality where
  /-- `ΚαθὙπεροχήν`. -/
  | inSuperiority
  /-- `ΚατἸσότητα`. -/
  | byEquality
  deriving DecidableEq, Fintype

/-- `ΟἰκιακὴΦιλία`: the three right household associations bijecting with the three right
constitutions (Θ.10 1160b22-1161a6, Θ.11 1161a10-30). -/
inductive HouseholdFriendship where
  /-- `ΠατρὸςΠρὸςΥἱεῖς` (Θ.10 1160b24-25). -/
  | fatherAndSons
  /-- `ἈνδρὸςΚαὶΓυναικός` (Θ.10 1160b32-33). -/
  | husbandAndWife
  /-- `Ἀδελφῶν` (Θ.10 1161a3-4). -/
  | siblings
  deriving DecidableEq, Fintype

/-- `ΟἰκιακὸνὉμοίωμα`: all nine household likenesses named in Θ.10 1160b22-1161a9. -/
inductive HouseholdLikeness where
  /-- `ΠατρὸςΠρὸςΥἱεῖς` (Θ.10 1160b24-27). -/
  | fatherAndSons
  /-- `ΠερσικὴΠατρική` (Θ.10 1160b27-28, 1160b31). -/
  | persianPaternal
  /-- `ΔεσπότουΠρὸςΔούλους` (Θ.10 1160b28-32, Θ.11 1161b5-6). -/
  | masterAndSlaves
  /-- `ἈνδρὸςΚαὶΓυναικός` (Θ.10 1160b32-35). -/
  | husbandAndWife
  /-- `ΚυριεύωνἈνήρ` (Θ.10 1160b35-36). -/
  | lordingHusband
  /-- `ἘπίκληροςΓυνή` (Θ.10 1161a1-3). -/
  | heiressWife
  /-- `Ἀδελφῶν` (Θ.10 1161a3-6). -/
  | siblings
  /-- `ἈδέσποτοςΟἴκησις` (Θ.10 1161a6-7). -/
  | masterlessHousehold
  /-- `ἈσθενὴςἌρχων` (Θ.10 1161a8-9). -/
  | weakRulerHousehold
  deriving DecidableEq, Fintype

/-- Right constitution to right household association (Θ.10 1160b24-1161a6). -/
-- ethica:begin householdFriendship
def householdFriendship : Correct → HouseholdFriendship
  | .kingship => .fatherAndSons
  | .aristocracy => .husbandAndWife
  | .timocracy => .siblings
-- ethica:end householdFriendship

/-- Inverse map from right household association to right constitution. -/
def HouseholdFriendship.correct : HouseholdFriendship → Correct
  | .fatherAndSons => .kingship
  | .husbandAndWife => .aristocracy
  | .siblings => .timocracy

/-- The two maps are inverse, and there are three right household associations (Θ.10
1160b24-1161a6). -/
theorem household_friendship_division :
    (∀ c, (householdFriendship c).correct = c) ∧
      (∀ f, householdFriendship f.correct = f) ∧
      Fintype.card HouseholdFriendship = 3 := by
  decide

/-- Whether each right household friendship is in superiority or in equality (Θ.7 1158b11-14,
Θ.11 1161a20-30). -/
-- ethica:begin householdEquality
def HouseholdFriendship.equality : HouseholdFriendship → FriendshipEquality
  | .fatherAndSons => .inSuperiority
  | .husbandAndWife => .inSuperiority
  | .siblings => .byEquality
-- ethica:end householdEquality

/-- Among the three right household friendships, siblings alone are in equality while paternal
and marital friendships are in superiority (Θ.7 1158b11-14, Θ.10 1161a3-4, Θ.11 1161a20-30). -/
theorem household_equality_partition :
    ∀ f : HouseholdFriendship, f.equality = .byEquality ↔ f = .siblings := by
  decide

/-- Embedding of the three right household associations into the nine Θ.10 likenesses. -/
-- ethica:begin householdToLikeness
def HouseholdFriendship.likeness : HouseholdFriendship → HouseholdLikeness
  | .fatherAndSons => .fatherAndSons
  | .husbandAndWife => .husbandAndWife
  | .siblings => .siblings
-- ethica:end householdToLikeness

/-- Constitutional analogue of each of the nine Θ.10 household likenesses (Θ.10 1160b24-1161a9). -/
-- ethica:begin likenessConstitution
def HouseholdLikeness.constitution : HouseholdLikeness → Constitution
  | .fatherAndSons => .correct .kingship
  | .persianPaternal => .deviation .tyranny
  | .masterAndSlaves => .deviation .tyranny
  | .husbandAndWife => .correct .aristocracy
  | .lordingHusband => .deviation .oligarchy
  | .heiressWife => .deviation .oligarchy
  | .siblings => .correct .timocracy
  | .masterlessHousehold => .deviation .democracy
  | .weakRulerHousehold => .deviation .democracy
-- ethica:end likenessConstitution

/-- Whether Aristotle marks the household rule as right in the household in Θ.10 (Θ.10
1160b30-32). -/
-- ethica:begin likenessRightInHousehold
def HouseholdLikeness.rightInHousehold : HouseholdLikeness → Bool
  | .fatherAndSons => true
  | .persianPaternal => false
  | .masterAndSlaves => true
  | .husbandAndWife => true
  | .lordingHusband => false
  | .heiressWife => false
  | .siblings => true
  | .masterlessHousehold => false
  | .weakRulerHousehold => false
-- ethica:end likenessRightInHousehold

/-- The right household friendship for a Θ.10 likeness, if it is one (Θ.11 1161a30-b8). -/
-- ethica:begin likenessFriendship
def HouseholdLikeness.friendship : HouseholdLikeness → Option HouseholdFriendship
  | .fatherAndSons => some .fatherAndSons
  | .persianPaternal => none
  | .masterAndSlaves => none
  | .husbandAndWife => some .husbandAndWife
  | .lordingHusband => none
  | .heiressWife => none
  | .siblings => some .siblings
  | .masterlessHousehold => none
  | .weakRulerHousehold => none
-- ethica:end likenessFriendship

/-- All nine Θ.10 household likenesses cover all six constitutions: one likeness per right
constitution and two per deviation (Θ.10 1160b24-1161a9). -/
theorem household_likeness_counts :
    Fintype.card HouseholdLikeness = 9 ∧
      (∀ c : Correct,
        (Finset.univ.filter fun h : HouseholdLikeness => h.constitution = .correct c).card = 1) ∧
      (∀ d : Deviation,
        (Finset.univ.filter fun h : HouseholdLikeness => h.constitution = .deviation d).card = 2) := by
  decide

/-- Master-to-slave is the unique household likeness whose household rightness in Θ.10
1160b30-32 diverges from the rightness of its constitutional analogue (`tyranny`). -/
theorem household_rightness_differs_only_for_despotic :
    ∀ h : HouseholdLikeness,
      (h.rightInHousehold ≠ match h.constitution with | .correct _ => true | .deviation _ => false) ↔
        h = .masterAndSlaves := by
  decide

/-- `HouseholdFriendship.likeness` is a right inverse of `HouseholdLikeness.friendship`, preserves
the right constitution and household rightness, and `friendship` selects exactly the likenesses
of right constitutions (Θ.10 1160b24-1161a9, Θ.11 1161a30-b8). -/
theorem household_friendship_embed_and_section :
    (∀ f : HouseholdFriendship,
        f.likeness.friendship = some f ∧
          f.likeness.constitution = .correct f.correct ∧
          f.likeness.rightInHousehold = true) ∧
      (∀ h : HouseholdLikeness, h.friendship.isSome ↔ ∃ c, h.constitution = .correct c) := by
  decide

/-! ## Self-control, acrasia, and endurance (Η.1, Η.7-9) -/

/-- `ΑἱρετὸνἬθους`: the three choiceworthy character opposites (Η.1 1145a16-27). -/
inductive ChoiceworthyCharacter where
  /-- `Ἀρετή`. -/
  | virtue
  /-- `Ἐγκράτεια`. -/
  | selfControl
  /-- `ἩρωικὴΚαὶΘεία`. -/
  | heroicAndDivine
  deriving DecidableEq, Fintype

/-- `ΦευκτὸνἬθους`: the three avoidable character kinds (Η.1 1145a15-27). -/
inductive AvoidableCharacter where
  /-- `Κακία`. -/
  | vice
  /-- `Ἀκρασία`. -/
  | acrasia
  /-- `Θηριότης`. -/
  | brutishness
  deriving DecidableEq, Fintype

/-- Choiceworthy character to its avoidable opposite (Η.1 1145a15-20). -/
-- ethica:begin avoidableCharacter
def avoidableCharacter : ChoiceworthyCharacter → AvoidableCharacter
  | .virtue => .vice
  | .selfControl => .acrasia
  | .heroicAndDivine => .brutishness
-- ethica:end avoidableCharacter

/-- Inverse map from avoidable character to its choiceworthy opposite. -/
def AvoidableCharacter.choiceworthy : AvoidableCharacter → ChoiceworthyCharacter
  | .vice => .virtue
  | .acrasia => .selfControl
  | .brutishness => .heroicAndDivine

/-- Whether the avoidable character kind lies within the human scale (Η.1 1145a25-27). -/
-- ethica:begin avoidableHuman
def AvoidableCharacter.human : AvoidableCharacter → Bool
  | .vice => true
  | .acrasia => true
  | .brutishness => false
-- ethica:end avoidableHuman

/-- Whether the choiceworthy character kind lies within the human scale (Η.1 1145a19-27). -/
-- ethica:begin choiceworthyHuman
def ChoiceworthyCharacter.human : ChoiceworthyCharacter → Bool
  | .virtue => true
  | .selfControl => true
  | .heroicAndDivine => false
-- ethica:end choiceworthyHuman

/-- The three avoidable and three choiceworthy character kinds biject and agree on the human vs
beyond-human boundary (Η.1 1145a15-27). -/
theorem avoidable_character_division :
    (∀ c, (avoidableCharacter c).choiceworthy = c) ∧
      (∀ a, avoidableCharacter a.choiceworthy = a) ∧
      Fintype.card AvoidableCharacter = 3 ∧
      (∀ a : AvoidableCharacter, a.human = a.choiceworthy.human) ∧
      (∀ a : AvoidableCharacter, a.human = false ↔ a = .brutishness) := by
  decide

/-- `ἘπιθυμίαςΣχέσις`: appetite and abiding by reason when the principle is preserved (Η.9
1151b34-1152a3). -/
inductive AppetiteStanding where
  /-- `ἌνευΦαύλων`. -/
  | noBadAppetites
  /-- `ΜετὰΦαύλων { ἐμμένει }`. -/
  | badAppetites (abides : Bool)
  deriving DecidableEq, Fintype

/-- `ΔιαφοραὶἘγκρατείας`: differentiae of the four human states around bodily pleasures (Η.8
1151a15-26, Η.9 1151b34-1152a6). -/
inductive SelfControlDifferentiae where
  /-- `ἈρχὴΣῴζεται`. -/
  | principlePreserved (standing : AppetiteStanding)
  /-- `ἈρχὴΦθείρεται`. -/
  | principleCorrupted
  deriving DecidableEq, Fintype

/-- `ἘγκρατείαςἝξις`: continent, temperate, acratic, intemperate, in Η.9 1151b34-1152a6 order. -/
inductive SelfControlState where
  /-- `Ἐγκρατής`. -/
  | continent
  /-- `Σώφρων`. -/
  | temperate
  /-- `Ἀκρατής`. -/
  | acratic
  /-- `Ἀκόλαστος`. -/
  | intemperate
  deriving DecidableEq, Fintype

/-- Differentiae to the four self-control states (Η.8 1151a15-26, Η.9 1151b34-1152a6). -/
-- ethica:begin selfControl
def selfControl : SelfControlDifferentiae → SelfControlState
  | .principlePreserved (.badAppetites true) => .continent
  | .principlePreserved .noBadAppetites => .temperate
  | .principlePreserved (.badAppetites false) => .acratic
  | .principleCorrupted => .intemperate
-- ethica:end selfControl

/-- Inverse map from self-control state to differentiae. -/
def SelfControlState.differentiae : SelfControlState → SelfControlDifferentiae
  | .continent => .principlePreserved (.badAppetites true)
  | .temperate => .principlePreserved .noBadAppetites
  | .acratic => .principlePreserved (.badAppetites false)
  | .intemperate => .principleCorrupted

/-- The four self-control states biject with their differentiae (Η.8 1151a15-26, Η.9
1151b34-1152a6). -/
theorem self_control_division :
    (∀ d, (selfControl d).differentiae = d) ∧
      (∀ s, selfControl s.differentiae = s) ∧
      Fintype.card SelfControlState = 4 := by
  decide

/-- Whether the practical principle is preserved (Η.8 1151a15-26). -/
-- ethica:begin selfControlPreservesPrinciple
def SelfControlState.preservesPrinciple : SelfControlState → Bool
  | .continent => true
  | .temperate => true
  | .acratic => true
  | .intemperate => false
-- ethica:end selfControlPreservesPrinciple

/-- Whether the agent has bad bodily appetites (Η.9 1151b34-1152a6). -/
-- ethica:begin selfControlHasBadAppetites
def SelfControlState.hasBadAppetites : SelfControlState → Bool
  | .continent => true
  | .temperate => false
  | .acratic => true
  | .intemperate => true
-- ethica:end selfControlHasBadAppetites

/-- Whether the agent acts in accord with right reason (Η.9 1151b34-1152a6). -/
-- ethica:begin selfControlActsByReason
def SelfControlState.actsByReason : SelfControlState → Bool
  | .continent => true
  | .temperate => true
  | .acratic => false
  | .intemperate => false
-- ethica:end selfControlActsByReason

/-- Whether the agent acts in accord with choice (Η.8 1150b30-31, 1151a6-7). -/
-- ethica:begin selfControlActsByChoice
def SelfControlState.actsByChoice : SelfControlState → Bool
  | .continent => true
  | .temperate => true
  | .acratic => false
  | .intemperate => true
-- ethica:end selfControlActsByChoice

/-- The four predicates uniquely identify each `SelfControlState` and isolate Aristotle's exact
contrasts: temperate alone lacks bad appetites, intemperate alone corrupts the principle,
acratic alone acts contrary to choice, and temperate and continent are exactly the states
acting by reason (Η.8 1150b30-1151a26, Η.9 1151b34-1152a6). -/
theorem self_control_signatures_distinct :
    (∀ a b : SelfControlState,
        (a.preservesPrinciple = b.preservesPrinciple ∧
          a.hasBadAppetites = b.hasBadAppetites ∧
          a.actsByReason = b.actsByReason ∧
          a.actsByChoice = b.actsByChoice) → a = b) ∧
      (∀ s : SelfControlState, s.hasBadAppetites = false ↔ s = .temperate) ∧
      (∀ s : SelfControlState, s.preservesPrinciple = false ↔ s = .intemperate) ∧
      (∀ s : SelfControlState, s.actsByChoice = false ↔ s = .acratic) ∧
      (∀ s : SelfControlState, s.actsByReason = true ↔ s = .temperate ∨ s = .continent) := by
  decide

/-- `ΠάθοςΚαρτερίας`: bodily pleasure or bodily pain (Η.7 1150a9-15). -/
inductive EnduranceAffection where
  /-- `Ἡδονή`. -/
  | pleasure
  /-- `Λύπη`. -/
  | pain
  deriving DecidableEq, Fintype

/-- `ΔιαφοραὶΚαρτερίας`: affection and whether the agent prevails or yields (Η.7 1150a9-15). -/
structure EnduranceDifferentiae where
  /-- `πάθος`. -/
  affection : EnduranceAffection
  /-- `κρατεῖ`. -/
  prevails : Bool
  deriving DecidableEq, Fintype

/-- `ΚαρτερίαςἝξις`: acratic, continent, soft, enduring, in Η.7 1150a13-15 order. -/
inductive EnduranceState where
  /-- `Ἀκρατής`. -/
  | acratic
  /-- `Ἐγκρατής`. -/
  | continent
  /-- `Μαλακός`. -/
  | soft
  /-- `Καρτερικός`. -/
  | enduring
  deriving DecidableEq, Fintype

/-- Differentiae to the four pleasure/pain states (Η.7 1150a13-15). -/
-- ethica:begin endurance
def endurance : EnduranceDifferentiae → EnduranceState
  | { affection := .pleasure, prevails := false } => .acratic
  | { affection := .pleasure, prevails := true } => .continent
  | { affection := .pain, prevails := false } => .soft
  | { affection := .pain, prevails := true } => .enduring
-- ethica:end endurance

/-- Inverse map from pleasure/pain state to differentiae. -/
def EnduranceState.differentiae : EnduranceState → EnduranceDifferentiae
  | .acratic => { affection := .pleasure, prevails := false }
  | .continent => { affection := .pleasure, prevails := true }
  | .soft => { affection := .pain, prevails := false }
  | .enduring => { affection := .pain, prevails := true }

/-- The four pleasure/pain states biject with their differentiae (Η.7 1150a9-15). -/
theorem endurance_division :
    (∀ d, (endurance d).differentiae = d) ∧
      (∀ e, endurance e.differentiae = e) ∧
      Fintype.card EnduranceState = 4 := by
  decide

/-- Opposite state about the same affection (Η.7 1150a32-33). -/
-- ethica:begin enduranceOpposite
def EnduranceState.opposite : EnduranceState → EnduranceState
  | .acratic => .continent
  | .continent => .acratic
  | .soft => .enduring
  | .enduring => .soft
-- ethica:end enduranceOpposite

/-- `EnduranceState.opposite` is a fixed-point-free involution preserving affection and flipping
`prevails` (Η.7 1150a32-33). -/
theorem endurance_opposite_involution :
    ∀ e : EnduranceState,
      e.opposite ≠ e ∧
        e.opposite.opposite = e ∧
        e.opposite.differentiae.affection = e.differentiae.affection ∧
        e.opposite.differentiae.prevails = !e.differentiae.prevails := by
  decide

/-- `ἈκρασίαςΕἶδος`: impetuosity and weakness, in Η.7 1150b19 order. -/
inductive AcrasiaSpecies where
  /-- `Προπέτεια` (Η.7 1150b19-28). -/
  | impetuosity
  /-- `Ἀσθένεια` (Η.7 1150b19-21). -/
  | weakness
  deriving DecidableEq, Fintype

/-- Prior deliberation to species of acrasia (Η.7 1150b19-22). -/
-- ethica:begin acrasiaSpecies
def acrasiaSpecies : Deliberation → AcrasiaSpecies
  | .unpremeditated => .impetuosity
  | .deliberated => .weakness
-- ethica:end acrasiaSpecies

/-- Inverse map from species of acrasia to prior deliberation. -/
def AcrasiaSpecies.deliberation : AcrasiaSpecies → Deliberation
  | .impetuosity => .unpremeditated
  | .weakness => .deliberated

/-- Impetuosity and weakness biject with unpremeditated and deliberated acts (Η.7 1150b19-22). -/
theorem acrasia_species_division :
    (∀ d, (acrasiaSpecies d).deliberation = d) ∧
      (∀ s, acrasiaSpecies s.deliberation = s) ∧
      Fintype.card AcrasiaSpecies = 2 := by
  decide

/-- Whether the first species of acrasia is better than the second (Η.8 1151a1-5). -/
-- ethica:begin acrasiaBetter
def AcrasiaSpecies.better : AcrasiaSpecies × AcrasiaSpecies → Bool
  | (.impetuosity, .impetuosity) => false
  | (.impetuosity, .weakness) => true
  | (.weakness, .impetuosity) => false
  | (.weakness, .weakness) => false
-- ethica:end acrasiaBetter

/-- Impetuosity is strictly better than weakness: irreflexive, asymmetric, and uniquely true on
`(.impetuosity, .weakness)` (Η.8 1151a1-5). -/
theorem acrasia_impetuosity_better :
    (∀ a : AcrasiaSpecies, AcrasiaSpecies.better (a, a) = false) ∧
      (∀ a b : AcrasiaSpecies,
        AcrasiaSpecies.better (a, b) = true → AcrasiaSpecies.better (b, a) = false) ∧
      (∀ a b : AcrasiaSpecies,
        AcrasiaSpecies.better (a, b) = true ↔ a = .impetuosity ∧ b = .weakness) := by
  decide

/-! ## Soul parts, virtue genera, ends, goods, and lives (Α.5, Α.7-8, Α.13, Β.1) -/

/-- `ΛόγουΜέθεξις`: how each soul part stands to reason (Α.13 1102b28-1103a3). -/
inductive ReasonParticipation where
  /-- `Οὐδαμῶς`. -/
  | none
  /-- `Κατήκοον`. -/
  | obedient
  /-- `Κυρίως`. -/
  | properly
  deriving DecidableEq, Fintype

/-- `ΨυχῆςΜόριον`: vegetative, appetitive, properly rational (Α.13 1102a27-1103a10). -/
inductive SoulPart where
  /-- `Φυτικόν`. -/
  | vegetative
  /-- `Ὀρεκτικόν`. -/
  | appetitive
  /-- `ΛόγονἜχον`. -/
  | rational
  deriving DecidableEq, Fintype

/-- `ἈρετῆςΓένεσις`: how each virtue genus arises (Β.1 1103a14-18). -/
inductive VirtueOrigin where
  /-- `ἘκΔιδασκαλίας`. -/
  | fromTeaching
  /-- `ἘξἜθους`. -/
  | fromHabit
  deriving DecidableEq, Fintype

/-- `ἈρετῆςΓένος`: intellectual and character virtue, in Α.13/Β.1 order (Α.13 1103a3-7, Β.1
1103a14-18). -/
inductive VirtueGenus where
  /-- `Διανοητική`. -/
  | intellectual
  /-- `Ἠθική`. -/
  | character
  deriving DecidableEq, Fintype

/-- Reason participation to soul part (Α.13 1102b28-1103a3). -/
-- ethica:begin soulPart
def soulPart : ReasonParticipation → SoulPart
  | .none => .vegetative
  | .obedient => .appetitive
  | .properly => .rational
-- ethica:end soulPart

/-- Inverse map from soul part to reason participation. -/
def SoulPart.participation : SoulPart → ReasonParticipation
  | .vegetative => .none
  | .appetitive => .obedient
  | .rational => .properly

/-- Whether the soul part belongs to the irrational side (Α.13 1102b28-31). -/
-- ethica:begin soulPartIrrational
def SoulPart.irrational : SoulPart → Bool
  | .vegetative => true
  | .appetitive => true
  | .rational => false
-- ethica:end soulPartIrrational

/-- Whether the soul part shares in reason properly or by obedience (Α.13 1102b28-1103a3). -/
-- ethica:begin soulPartSharesReason
def SoulPart.sharesReason : SoulPart → Bool
  | .vegetative => false
  | .appetitive => true
  | .rational => true
-- ethica:end soulPartSharesReason

/-- Human virtue genus seated in each soul part (Α.13 1102b11-12, 1103a3-7). -/
-- ethica:begin soulPartVirtueGenus
def SoulPart.virtueGenus : SoulPart → Option VirtueGenus
  | .vegetative => none
  | .appetitive => some .character
  | .rational => some .intellectual
-- ethica:end soulPartVirtueGenus

/-- The three soul parts biject with `ReasonParticipation`; `appetitive` is uniquely both
irrational and sharing in reason; and a part has a human virtue genus iff it shares in reason
(Α.13 1102b11-12, 1102b28-1103a7). -/
theorem soul_part_division :
    (∀ r, (soulPart r).participation = r) ∧
      (∀ p, soulPart p.participation = p) ∧
      Fintype.card SoulPart = 3 ∧
      (∀ p : SoulPart, (p.irrational = true ∧ p.sharesReason = true) ↔ p = .appetitive) ∧
      (∀ p : SoulPart, p.virtueGenus.isSome ↔ p.sharesReason = true) := by
  decide

/-- Virtue origin to virtue genus (Β.1 1103a14-18). -/
-- ethica:begin virtueGenus
def virtueGenus : VirtueOrigin → VirtueGenus
  | .fromTeaching => .intellectual
  | .fromHabit => .character
-- ethica:end virtueGenus

/-- Inverse map from virtue genus to virtue origin. -/
def VirtueGenus.origin : VirtueGenus → VirtueOrigin
  | .intellectual => .fromTeaching
  | .character => .fromHabit

/-- Soul part seated by each virtue genus (Α.13 1103a1-7). -/
-- ethica:begin virtueGenusPart
def VirtueGenus.part : VirtueGenus → SoulPart
  | .intellectual => .rational
  | .character => .appetitive
-- ethica:end virtueGenusPart

/-- Intellectual and character virtue biject with teaching and habit and round-trip cleanly with
`SoulPart.virtueGenus` (Α.13 1103a1-7, Β.1 1103a14-18). -/
theorem virtue_genus_division :
    (∀ o, (virtueGenus o).origin = o) ∧
      (∀ g, virtueGenus g.origin = g) ∧
      Fintype.card VirtueGenus = 2 ∧
      VirtueGenus.intellectual.part = .rational ∧
      VirtueGenus.character.part = .appetitive ∧
      (∀ g : VirtueGenus, g.part.virtueGenus = some g) := by
  decide

/-- `ΔιαφοραὶΤέλους`: chosen only for another, or for itself (with or without also for another),
Α.7 1097a25-b6. -/
inductive EndDifferentiae where
  /-- `ΟὐΚαθΑὑτό`. -/
  | notForSelf
  /-- `ΚαθΑὑτό { καὶ_δι_ἄλλο }`. -/
  | forSelf (alsoForOther : Bool)
  deriving DecidableEq, Fintype

/-- `ΤέλουςΕἶδος`: instrumental, dual, or unqualifiedly complete end, in Α.7 1097a25-b6 order. -/
inductive EndKind where
  /-- `ΔιἝτερονΜόνον`. -/
  | forOtherOnly
  /-- `ΔιΑὑτὸΚαὶΔιἝτερον`. -/
  | forSelfAndOther
  /-- `ἉπλῶςΤέλειον`. -/
  | unqualifiedComplete
  deriving DecidableEq, Fintype

/-- Differentiae to end kind (Α.7 1097a25-b6). -/
-- ethica:begin endKind
def endKind : EndDifferentiae → EndKind
  | .notForSelf => .forOtherOnly
  | .forSelf true => .forSelfAndOther
  | .forSelf false => .unqualifiedComplete
-- ethica:end endKind

/-- Inverse map from end kind to differentiae. -/
def EndKind.differentiae : EndKind → EndDifferentiae
  | .forOtherOnly => .notForSelf
  | .forSelfAndOther => .forSelf true
  | .unqualifiedComplete => .forSelf false

/-- Whether the end is chosen for itself (Α.7 1097a30-b6). -/
-- ethica:begin endChosenForSelf
def EndKind.chosenForSelf : EndKind → Bool
  | .forOtherOnly => false
  | .forSelfAndOther => true
  | .unqualifiedComplete => true
-- ethica:end endChosenForSelf

/-- Whether the end is chosen for another (Α.7 1097a25-b6). -/
-- ethica:begin endChosenForOther
def EndKind.chosenForOther : EndKind → Bool
  | .forOtherOnly => true
  | .forSelfAndOther => true
  | .unqualifiedComplete => false
-- ethica:end endChosenForOther

/-- Whether the end is unqualifiedly complete (Α.7 1097a33-34). -/
-- ethica:begin endCompleteUnqualified
def EndKind.completeUnqualified : EndKind → Bool
  | .forOtherOnly => false
  | .forSelfAndOther => false
  | .unqualifiedComplete => true
-- ethica:end endCompleteUnqualified

/-- Strict completeness order on ends (Α.7 1097a30-34). -/
-- ethica:begin endMoreComplete
def EndKind.moreComplete : EndKind × EndKind → Bool
  | (.forOtherOnly, .forOtherOnly) => false
  | (.forOtherOnly, .forSelfAndOther) => false
  | (.forOtherOnly, .unqualifiedComplete) => false
  | (.forSelfAndOther, .forOtherOnly) => true
  | (.forSelfAndOther, .forSelfAndOther) => false
  | (.forSelfAndOther, .unqualifiedComplete) => false
  | (.unqualifiedComplete, .forOtherOnly) => true
  | (.unqualifiedComplete, .forSelfAndOther) => true
  | (.unqualifiedComplete, .unqualifiedComplete) => false
-- ethica:end endMoreComplete

/-- The three end kinds biject with their differentiae (Α.7 1097a25-b6). -/
theorem end_kind_division :
    (∀ d, (endKind d).differentiae = d) ∧
      (∀ e, endKind e.differentiae = e) ∧
      Fintype.card EndKind = 3 := by
  decide

/-- Every end is chosen for self or for another; `completeUnqualified` holds iff chosen for self
and never for another; and `moreComplete` is a strict total order with `unqualifiedComplete`
strictly greatest and `forOtherOnly` strictly least (Α.7 1097a25-b6). -/
theorem end_kind_completeness_order :
    (∀ e : EndKind, e.chosenForSelf = true ∨ e.chosenForOther = true) ∧
      (∀ e : EndKind,
        e.completeUnqualified = true ↔ (e.chosenForSelf = true ∧ e.chosenForOther = false)) ∧
      (∀ a : EndKind, EndKind.moreComplete (a, a) = false) ∧
      (∀ a b : EndKind,
        EndKind.moreComplete (a, b) = true → EndKind.moreComplete (b, a) = false) ∧
      (∀ a b c : EndKind,
        EndKind.moreComplete (a, b) = true →
          EndKind.moreComplete (b, c) = true →
            EndKind.moreComplete (a, c) = true) ∧
      (∀ a b : EndKind,
        a ≠ b → EndKind.moreComplete (a, b) = true ∨ EndKind.moreComplete (b, a) = true) ∧
      (∀ e : EndKind, e ≠ .unqualifiedComplete → EndKind.moreComplete (.unqualifiedComplete, e) = true) ∧
      (∀ e : EndKind, e ≠ .forOtherOnly → EndKind.moreComplete (e, .forOtherOnly) = true) := by
  decide

/-- `ἈνθρώπουΜέρος`: soul or body (Α.8 1098b12-15). -/
inductive HumanPart where
  /-- `Ψυχή`. -/
  | soul
  /-- `Σῶμα`. -/
  | body
  deriving DecidableEq, Fintype

/-- `ἈγαθοῦΧώρα`: external or internal (soul or body), Α.8 1098b12-15. -/
inductive GoodLocation where
  /-- `Ἐκτός`. -/
  | external
  /-- `Ἐντός`. -/
  | internal (part : HumanPart)
  deriving DecidableEq, Fintype

/-- `ἈγαθοῦΕἶδος`: external, of the soul, of the body, in Α.8 1098b12-15 order. -/
inductive GoodKind where
  /-- `Ἐκτός`. -/
  | external
  /-- `ΠερὶΨυχήν`. -/
  | ofSoul
  /-- `ΠερὶΣῶμα`. -/
  | ofBody
  deriving DecidableEq, Fintype

/-- Location to good kind (Α.8 1098b12-15). -/
-- ethica:begin goodKind
def goodKind : GoodLocation → GoodKind
  | .external => .external
  | .internal .soul => .ofSoul
  | .internal .body => .ofBody
-- ethica:end goodKind

/-- Inverse map from good kind to location. -/
def GoodKind.location : GoodKind → GoodLocation
  | .external => .external
  | .ofSoul => .internal .soul
  | .ofBody => .internal .body

/-- Whether the good kind is chief and most properly good (Α.8 1098b14-15). -/
-- ethica:begin goodKindChief
def GoodKind.chief : GoodKind → Bool
  | .external => false
  | .ofSoul => true
  | .ofBody => false
-- ethica:end goodKindChief

/-- The three good kinds biject with their locations, and goods of the soul are uniquely chief
(Α.8 1098b12-16). -/
theorem good_kind_division :
    (∀ l, (goodKind l).location = l) ∧
      (∀ g, goodKind g.location = g) ∧
      Fintype.card GoodKind = 3 ∧
      (∀ g : GoodKind, g.chief = true ↔ g = .ofSoul) := by
  decide

/-- `ΒίουΤέλος`: the supposed end of each prominent life (Α.5 1095b14-1096a5). -/
inductive LifeEnd where
  /-- `Ἡδονή`. -/
  | pleasure
  /-- `ΤιμὴἪἈρετή`. -/
  | honourOrVirtue
  /-- `Θεωρία`. -/
  | contemplation
  deriving DecidableEq, Fintype

/-- `Βίος`: the three prominent lives in Α.5 1095b17-19 order. -/
inductive LifeKind where
  /-- `Ἀπολαυστικός`. -/
  | enjoyment
  /-- `Πολιτικός`. -/
  | political
  /-- `Θεωρητικός`. -/
  | contemplative
  deriving DecidableEq, Fintype

/-- Supposed end to prominent life (Α.5 1095b14-1096a5). -/
-- ethica:begin lifeKind
def lifeKind : LifeEnd → LifeKind
  | .pleasure => .enjoyment
  | .honourOrVirtue => .political
  | .contemplation => .contemplative
-- ethica:end lifeKind

/-- Inverse map from prominent life to its supposed end. -/
def LifeKind.lifeEnd : LifeKind → LifeEnd
  | .enjoyment => .pleasure
  | .political => .honourOrVirtue
  | .contemplative => .contemplation

/-- The three prominent lives biject with their supposed ends (Α.5 1095b14-1096a5). -/
theorem life_kind_division :
    (∀ e, (lifeKind e).lifeEnd = e) ∧
      (∀ l, lifeKind l.lifeEnd = l) ∧
      Fintype.card LifeKind = 3 := by
  decide

/-! ## Activity, motion, and contemplative happiness (Κ.3-4, Κ.7-8) -/

/-- `ΧρονικὴΤελειότης`: complete at any moment vs only over the whole time (Κ.4 1174a14-b9). -/
inductive TemporalCompleteness where
  /-- `ἘνὉτῳοῦνΧρόνῳ`. -/
  | atAnyMoment
  /-- `ἘνἍπαντιΜόνον`. -/
  | onlyOverWhole
  deriving DecidableEq, Fintype

/-- `ἘνεργείαςΕἶδος`: activity and motion, in Κ.4 1174a14-21 order. -/
inductive ActivityKind where
  /-- `Ἐνέργεια`. -/
  | activity
  /-- `Κίνησις`. -/
  | motion
  deriving DecidableEq, Fintype

/-- Temporal completeness to activity or motion (Κ.4 1174a14-b9). -/
-- ethica:begin activityKind
def activityKind : TemporalCompleteness → ActivityKind
  | .atAnyMoment => .activity
  | .onlyOverWhole => .motion
-- ethica:end activityKind

/-- Inverse map from activity or motion to temporal completeness. -/
def ActivityKind.completeness : ActivityKind → TemporalCompleteness
  | .activity => .atAnyMoment
  | .motion => .onlyOverWhole

/-- Whether the kind is a whole in the now (Κ.4 1174b7-9). -/
-- ethica:begin activityWholeInNow
def ActivityKind.wholeInNow : ActivityKind → Bool
  | .activity => true
  | .motion => false
-- ethica:end activityWholeInNow

/-- Whether speed and slowness belong to the kind (Κ.3 1173a32-b4). -/
-- ethica:begin activityHasSpeed
def ActivityKind.hasSpeed : ActivityKind → Bool
  | .activity => false
  | .motion => true
-- ethica:end activityHasSpeed

/-- Whether the kind is incomplete in its temporal parts (Κ.4 1174a21-29). -/
-- ethica:begin activityIncompleteInParts
def ActivityKind.incompleteInParts : ActivityKind → Bool
  | .activity => false
  | .motion => true
-- ethica:end activityIncompleteInParts

/-- Activity and motion biject with temporal completeness and are opposed on wholeness in the
now, speed, and incompleteness in parts (Κ.3 1173a32-b4, Κ.4 1174a14-b9). -/
theorem activity_motion_division :
    (∀ c, (activityKind c).completeness = c) ∧
      (∀ a, activityKind a.completeness = a) ∧
      Fintype.card ActivityKind = 2 ∧
      (∀ a : ActivityKind, a.wholeInNow = true ↔ a = .activity) ∧
      (∀ a : ActivityKind, a.wholeInNow = !a.hasSpeed ∧ a.hasSpeed = a.incompleteInParts) := by
  decide

/-- `ΕὐδαιμονίαςΕἶδος`: complete (contemplative) vs secondary (practical) happiness, in Κ.7-8
order. -/
inductive HappinessKind where
  /-- `Τελεία`. -/
  | complete
  /-- `Δευτέρως`. -/
  | secondary
  deriving DecidableEq, Fintype

/-- Rational soul part to kind of happiness (Κ.7 1177a12-18, Κ.8 1178a9-23). -/
-- ethica:begin happinessKind
def happinessKind : RationalPart → HappinessKind
  | .scientific => .complete
  | .calculative => .secondary
-- ethica:end happinessKind

/-- Inverse map from kind of happiness to rational soul part. -/
def HappinessKind.rationalPart : HappinessKind → RationalPart
  | .complete => .scientific
  | .secondary => .calculative

/-- Leading intellectual virtue of each kind of happiness (Ζ.12 1144a1-3, Κ.7-8). -/
-- ethica:begin happinessVirtue
def HappinessKind.virtue : HappinessKind → IntellectualState
  | .complete => .wisdom
  | .secondary => .practicalWisdom
-- ethica:end happinessVirtue

/-- Corresponding prominent life from Α.5 (Κ.7-8). -/
-- ethica:begin happinessLife
def HappinessKind.life : HappinessKind → LifeKind
  | .complete => .contemplative
  | .secondary => .political
-- ethica:end happinessLife

/-- Whether external equipment is required for the activity itself (Κ.8 1178b1-5). -/
-- ethica:begin happinessNeedsEquipment
def HappinessKind.needsEquipment : HappinessKind → Bool
  | .complete => false
  | .secondary => true
-- ethica:end happinessNeedsEquipment

/-- Strict superiority of complete over secondary happiness (Κ.7 1177b26-1178a9). -/
-- ethica:begin happinessBetter
def HappinessKind.better : HappinessKind × HappinessKind → Bool
  | (.complete, .complete) => false
  | (.complete, .secondary) => true
  | (.secondary, .complete) => false
  | (.secondary, .secondary) => false
-- ethica:end happinessBetter

/-- Complete and secondary happiness biject with `RationalPart`, and complete happiness is
strictly superior and uniquely self-sufficient in activity (Κ.7 1177a12-b29, Κ.8 1178a9-b7). -/
theorem happiness_kind_division :
    (∀ r, (happinessKind r).rationalPart = r) ∧
      (∀ h, happinessKind h.rationalPart = h) ∧
      Fintype.card HappinessKind = 2 ∧
      (∀ a b : HappinessKind, HappinessKind.better (a, b) = true ↔ a = .complete ∧ b = .secondary) ∧
      (∀ h : HappinessKind, h.needsEquipment = false ↔ h = .complete) := by
  decide

/-- Cross-book coherence (Α.5, Ζ.12, Κ.7-8): each kind of happiness is led by the unique virtue
of its rational soul part (`wisdom` for `scientific`, `practicalWisdom` for `calculative`), and
neither corresponds to the life of enjoyment. -/
theorem happiness_uses_part_unique_virtue :
    (∀ h : HappinessKind,
        h.virtue.virtueOfPart = some h.rationalPart ∧ h.life ≠ .enjoyment) ∧
      HappinessKind.complete.life = .contemplative ∧
      HappinessKind.secondary.life = .political := by
  decide

/-- `ΘεωρίαςΜέτρον`: measure of participation in contemplation (Κ.8 1178b24-29). -/
inductive ContemplationMeasure where
  /-- `ἍπαςὉΒίος`. -/
  | wholeLife
  /-- `ὉμοίωμάΤι`. -/
  | likeness
  /-- `Οὐδαμῇ`. -/
  | none
  deriving DecidableEq, Fintype

/-- `ΘεωρίαςΜετέχον`: gods, humans, other animals, in Κ.8 1178b25-28 order. -/
inductive ContemplationSharer where
  /-- `Θεός`. -/
  | god
  /-- `Ἄνθρωπος`. -/
  | human
  /-- `ΛοιπὸνΖῷον`. -/
  | otherAnimal
  deriving DecidableEq, Fintype

/-- Measure of contemplation to living kind (Κ.8 1178b25-28). -/
-- ethica:begin contemplationSharer
def contemplationSharer : ContemplationMeasure → ContemplationSharer
  | .wholeLife => .god
  | .likeness => .human
  | .none => .otherAnimal
-- ethica:end contemplationSharer

/-- Inverse map from living kind to measure of contemplation. -/
def ContemplationSharer.measure : ContemplationSharer → ContemplationMeasure
  | .god => .wholeLife
  | .human => .likeness
  | .otherAnimal => .none

/-- Whether the living kind shares in contemplation (Κ.8 1178b25-28). -/
-- ethica:begin contemplationSharerShares
def ContemplationSharer.sharesContemplation : ContemplationSharer → Bool
  | .god => true
  | .human => true
  | .otherAnimal => false
-- ethica:end contemplationSharerShares

/-- Whether the living kind shares in happiness (Κ.8 1178b24-29). -/
-- ethica:begin contemplationSharerHappy
def ContemplationSharer.happy : ContemplationSharer → Bool
  | .god => true
  | .human => true
  | .otherAnimal => false
-- ethica:end contemplationSharerHappy

/-- Gods, humans, and other animals biject with contemplation measure, and happiness holds iff
contemplation is shared (Κ.8 1178b24-29). -/
theorem contemplation_sharer_division :
    (∀ m, (contemplationSharer m).measure = m) ∧
      (∀ s, contemplationSharer s.measure = s) ∧
      Fintype.card ContemplationSharer = 3 ∧
      (∀ s : ContemplationSharer, s.happy = s.sharesContemplation) ∧
      (∀ s : ContemplationSharer, s.happy = false ↔ s = .otherAnimal) := by
  decide

/-! ## Soul occurrences and kinds of mean (Β.5-6) -/

/-- `ΔιαφοραὶΓινομένου`: unpraised (`moved`) vs disposed toward feelings (Β.5 1105b23-1106a9). -/
inductive OccurrenceDifferentiae where
  /-- `Ἀνεπαίνετον { κινεῖται }`. -/
  | unpraised (moved : Bool)
  /-- `ΔιακεῖσθαίΠως`. -/
  | disposed
  deriving DecidableEq, Fintype

/-- `ΨυχῆςΓινόμενον`: feeling, capacity, state, in Β.5 1105b20 order. -/
inductive SoulOccurrence where
  /-- `Πάθος`. -/
  | passion
  /-- `Δύναμις`. -/
  | capacity
  /-- `Ἕξις`. -/
  | state
  deriving DecidableEq, Fintype

/-- Differentiae to soul occurrence (Β.5 1105b19-1106a13). -/
-- ethica:begin soulOccurrence
def soulOccurrence : OccurrenceDifferentiae → SoulOccurrence
  | .unpraised true => .passion
  | .unpraised false => .capacity
  | .disposed => .state
-- ethica:end soulOccurrence

/-- Inverse map from soul occurrence to differentiae. -/
def SoulOccurrence.differentiae : SoulOccurrence → OccurrenceDifferentiae
  | .passion => .unpraised true
  | .capacity => .unpraised false
  | .state => .disposed

/-- Whether we are praised or blamed for the occurrence in Β.5 (Β.5 1105b31-1106a9). -/
-- ethica:begin soulOccurrencePraisedOrBlamed
def SoulOccurrence.praisedOrBlamed : SoulOccurrence → Bool
  | .passion => false
  | .capacity => false
  | .state => true
-- ethica:end soulOccurrencePraisedOrBlamed

/-- Whether we are said to be moved by the occurrence (Β.5 1106a4-6). -/
-- ethica:begin soulOccurrenceMoved
def SoulOccurrence.moved : SoulOccurrence → Bool
  | .passion => true
  | .capacity => false
  | .state => false
-- ethica:end soulOccurrenceMoved

/-- Whether the occurrence belongs uniformly by nature (Β.5 1106a9-10, Ζ.13 1144b8-9). -/
-- ethica:begin soulOccurrenceByNature
def SoulOccurrence.byNature : SoulOccurrence → Option Bool
  | .passion => none
  | .capacity => some true
  | .state => none
-- ethica:end soulOccurrenceByNature

/-- Whether this is the genus of virtue (Β.5 1106a10-13). -/
-- ethica:begin soulOccurrenceVirtueGenus
def SoulOccurrence.virtueGenus : SoulOccurrence → Bool
  | .passion => false
  | .capacity => false
  | .state => true
-- ethica:end soulOccurrenceVirtueGenus

/-- Soul occurrences biject with Β.5 differentiae; `state` is uniquely praised/blamed and the
genus of virtue, `passion` is uniquely moved, and `capacity` is uniquely uniformly by nature (Β.5
1105b19-1106a13, Ζ.13 1144b8-9). -/
theorem soul_occurrence_division :
    (∀ d, (soulOccurrence d).differentiae = d) ∧
      (∀ o, soulOccurrence o.differentiae = o) ∧
      Fintype.card SoulOccurrence = 3 ∧
      (∀ o : SoulOccurrence, o.praisedOrBlamed = true ↔ o = .state) ∧
      (∀ o : SoulOccurrence, o.virtueGenus = true ↔ o = .state) ∧
      (∀ o : SoulOccurrence, o.moved = true ↔ o = .passion) ∧
      (∀ o : SoulOccurrence, o.byNature = some true ↔ o = .capacity) ∧
      SoulOccurrence.state.byNature = none ∧
      SoulOccurrence.passion.byNature = none := by
  decide

/-- `ΜέσουὍρος`: equidistant and uniform for all vs neither excessive nor deficient for us (Β.6
1106a26-36). -/
inductive MeanRule where
  /-- `ἛνΚαὶΤὸΑὐτὸΠᾶσιν`. -/
  | sameForAll
  /-- `ΜήτεΠλεονάζονΜήτἘλλεῖπον`. -/
  | neitherExcessNorDeficiency
  deriving DecidableEq, Fintype

/-- `ΜέσουΕἶδος`: mean of the thing vs mean relative to us, in Β.6 1106a27-32 order. -/
inductive MeanKind where
  /-- `ΤοῦΠράγματος`. -/
  | ofThing
  /-- `ΠρὸςἩμᾶς`. -/
  | relativeToUs
  deriving DecidableEq, Fintype

/-- Mean rule to kind of mean (Β.6 1106a27-32). -/
-- ethica:begin meanKind
def meanKind : MeanRule → MeanKind
  | .sameForAll => .ofThing
  | .neitherExcessNorDeficiency => .relativeToUs
-- ethica:end meanKind

/-- Inverse map from kind of mean to mean rule. -/
def MeanKind.rule : MeanKind → MeanRule
  | .ofThing => .sameForAll
  | .relativeToUs => .neitherExcessNorDeficiency

/-- Whether the mean is one and the same for everyone (Β.6 1106a30-32). -/
-- ethica:begin meanSameForAll
def MeanKind.sameForAll : MeanKind → Bool
  | .ofThing => true
  | .relativeToUs => false
-- ethica:end meanSameForAll

/-- Whether character virtue lies in this kind of mean (Β.6 1106b6-7, 1106b36). -/
-- ethica:begin meanOfVirtue
def MeanKind.ofVirtue : MeanKind → Bool
  | .ofThing => false
  | .relativeToUs => true
-- ethica:end meanOfVirtue

/-- Explicitly stated proportion of the mean (Β.6 1106a35-36). -/
-- ethica:begin meanProportion
def MeanKind.proportion : MeanKind → Option Proportion
  | .ofThing => some .arithmetic
  | .relativeToUs => none
-- ethica:end meanProportion

/-- The two kinds of mean biject with their rules: the mean of the thing is uniquely uniform and
arithmetic, while the mean relative to us is uniquely virtue's mean (Β.6 1106a26-b7, 1106b36). -/
theorem mean_kind_division :
    (∀ r, (meanKind r).rule = r) ∧
      (∀ m, meanKind m.rule = m) ∧
      Fintype.card MeanKind = 2 ∧
      (∀ m : MeanKind, m.sameForAll = true ↔ m = .ofThing) ∧
      (∀ m : MeanKind, m.ofVirtue = true ↔ m = .relativeToUs) ∧
      (∀ m : MeanKind, m.proportion = some .arithmetic ↔ m = .ofThing) ∧
      MeanKind.relativeToUs.proportion = none := by
  decide

/-- `ΠρὸςΜεσότητα`: admits a mean vs directly named with badness (Β.6 1107a8-27). -/
inductive MeanStanding where
  /-- `Μεσοῦται`. -/
  | admitsMean
  /-- `ΣυνειλημμένονΜετὰΦαυλότητος`. -/
  | boundWithBadness
  deriving DecidableEq, Fintype

/-- `ΜεσότητοςΔεκτικόν`: mean-receptive vs intrinsically bad actions/feelings (Β.6 1107a8-15). -/
inductive MeanReceptivity where
  /-- `Ἐπιδεκτικόν`. -/
  | receptive
  /-- `ΑὐτόθενΦαῦλον`. -/
  | intrinsicallyBad
  deriving DecidableEq, Fintype

/-- Mean standing to receptivity kind (Β.6 1107a8-15). -/
-- ethica:begin meanReceptivity
def meanReceptivity : MeanStanding → MeanReceptivity
  | .admitsMean => .receptive
  | .boundWithBadness => .intrinsicallyBad
-- ethica:end meanReceptivity

/-- Inverse map from receptivity kind to mean standing. -/
def MeanReceptivity.standing : MeanReceptivity → MeanStanding
  | .receptive => .admitsMean
  | .intrinsicallyBad => .boundWithBadness

/-- Whether the action or feeling admits a mean (Β.6 1107a8-9). -/
-- ethica:begin meanReceptivityAdmitsMean
def MeanReceptivity.admitsMean : MeanReceptivity → Bool
  | .receptive => true
  | .intrinsicallyBad => false
-- ethica:end meanReceptivityAdmitsMean

/-- Whether acting or feeling thus is always in error (Β.6 1107a14-15). -/
-- ethica:begin meanReceptivityAlwaysErred
def MeanReceptivity.alwaysErred : MeanReceptivity → Bool
  | .receptive => false
  | .intrinsicallyBad => true
-- ethica:end meanReceptivityAlwaysErred

/-- Mean-receptive and intrinsically bad actions/feelings biject with their Β.6 standing and
partition admitting a mean against always erring (Β.6 1107a8-17). -/
theorem mean_receptivity_division :
    (∀ s, (meanReceptivity s).standing = s) ∧
      (∀ r, meanReceptivity r.standing = r) ∧
      Fintype.card MeanReceptivity = 2 ∧
      (∀ r : MeanReceptivity, r.admitsMean = true ↔ r = .receptive) ∧
      (∀ r : MeanReceptivity, r.alwaysErred = !r.admitsMean) := by
  decide

/-! ## Political justice, enacted acts, and equity (Ε.7, Ε.10) -/

/-- `ΔικαίουἸσχύς`: same force everywhere vs by convention and enactment (Ε.7 1134b18-32). -/
inductive JusticeForce where
  /-- `ΠανταχοῦἩΑὐτή`. -/
  | sameEverywhere
  /-- `ΣυνθήκῃΚαὶΘέσει`. -/
  | byConvention
  deriving DecidableEq, Fintype

/-- `ΠολιτικὸνΔίκαιον`: natural and legal political justice, in Ε.7 1134b18-19 order. -/
inductive PoliticalJustice where
  /-- `Φυσικόν`. -/
  | natural
  /-- `Νομικόν`. -/
  | legal
  deriving DecidableEq, Fintype

/-- Force of justice to political justice kind (Ε.7 1134b18-21). -/
-- ethica:begin politicalJustice
def politicalJustice : JusticeForce → PoliticalJustice
  | .sameEverywhere => .natural
  | .byConvention => .legal
-- ethica:end politicalJustice

/-- Inverse map from political justice kind to force of justice. -/
def PoliticalJustice.force : PoliticalJustice → JusticeForce
  | .natural => .sameEverywhere
  | .legal => .byConvention

/-- Whether the kind has the same force everywhere (Ε.7 1134b19-20). -/
-- ethica:begin politicalJusticeSameEverywhere
def PoliticalJustice.sameEverywhere : PoliticalJustice → Bool
  | .natural => true
  | .legal => false
-- ethica:end politicalJusticeSameEverywhere

/-- Whether the kind is mutable among humans (Ε.7 1134b28-30). -/
-- ethica:begin politicalJusticeMutableHere
def PoliticalJustice.mutableHere : PoliticalJustice → Bool
  | .natural => true
  | .legal => true
-- ethica:end politicalJusticeMutableHere

/-- Natural and legal political justice biject with force; natural justice uniquely has the same
force everywhere, yet among humans both are mutable (Ε.7 1134b18-30). -/
theorem political_justice_division :
    (∀ f, (politicalJustice f).force = f) ∧
      (∀ j, politicalJustice j.force = j) ∧
      Fintype.card PoliticalJustice = 2 ∧
      (∀ j : PoliticalJustice, j.sameEverywhere = true ↔ j = .natural) ∧
      (∀ j : PoliticalJustice, j.mutableHere = true) := by
  decide

/-- `ΔικαίουΠρᾶξις`: unjust, unjust act, just, just act, following Ε.7 1135a9-13's before-and-after
explanation (1135a8-9 lists `ἀδίκημα` before `ἄδικον`), qualified by Ε.8 1135a15-28's voluntariness
requirement. -/
inductive JustDeed where
  /-- `Ἄδικον`. -/
  | unjust
  /-- `Ἀδίκημα`. -/
  | unjustAct
  /-- `Δίκαιον`. -/
  | just
  /-- `Δικαιοπράγημα`. -/
  | justAct
  deriving DecidableEq, Fintype

/-- `(δίκαιον, ἑκουσίως_πραχθέν)` to `JustDeed` (Ε.7 1135a8-13, Ε.8 1135a15-23). -/
-- ethica:begin justDeed
def justDeed : Bool × Bool → JustDeed
  | (false, false) => .unjust
  | (false, true) => .unjustAct
  | (true, false) => .just
  | (true, true) => .justAct
-- ethica:end justDeed

/-- Inverse map from `JustDeed` to `(δίκαιον, ἑκουσίως_πραχθέν)`. -/
def JustDeed.differentiae : JustDeed → Bool × Bool
  | .unjust => (false, false)
  | .unjustAct => (false, true)
  | .just => (true, false)
  | .justAct => (true, true)

/-- Whether the kind is just by nature or convention (Ε.7 1135a8-11). -/
-- ethica:begin justDeedIsJust
def JustDeed.isJust : JustDeed → Bool
  | .unjust => false
  | .unjustAct => false
  | .just => true
  | .justAct => true
-- ethica:end justDeedIsJust

/-- Whether the kind has been enacted voluntarily (Ε.7 1135a10-13, Ε.8 1135a15-23). -/
-- ethica:begin justDeedEnactedVoluntarily
def JustDeed.enactedVoluntarily : JustDeed → Bool
  | .unjust => false
  | .unjustAct => true
  | .just => false
  | .justAct => true
-- ethica:end justDeedEnactedVoluntarily

/-- Classifies an enacted just/unjust occurrence by `VoluntaryKind` (Ε.8 1135a15-28). -/
-- ethica:begin justDeedFromVoluntary
def justDeedFromVoluntary : Bool × VoluntaryKind → JustDeed
  | (false, .byForce) => .unjust
  | (false, .mixed) => .unjustAct
  | (false, .throughIgnorance) => .unjust
  | (false, .nonVoluntary) => .unjust
  | (false, .voluntary) => .unjustAct
  | (true, .byForce) => .just
  | (true, .mixed) => .justAct
  | (true, .throughIgnorance) => .just
  | (true, .nonVoluntary) => .just
  | (true, .voluntary) => .justAct
-- ethica:end justDeedFromVoluntary

/-- Unjust/just before and after voluntary enactment biject with `Bool × Bool`, forced acts (such
as Ε.8 1135a26-28's grabbed hand) never yield `.unjustAct` or `.justAct`, and `justDeedFromVoluntary`
coheres exactly with `voluntaryHarm` (Ε.7 1135a8-13, Ε.8 1135a15-28). -/
theorem just_deed_division :
    (∀ p, (justDeed p).differentiae = p) ∧
      (∀ d, justDeed d.differentiae = d) ∧
      Fintype.card JustDeed = 4 ∧
      (∀ d : JustDeed, (d.isJust, d.enactedVoluntarily) = d.differentiae) ∧
      justDeedFromVoluntary (false, .byForce) = .unjust ∧
      justDeedFromVoluntary (true, .byForce) = .just ∧
      (∀ (isJust : Bool) (k : VoluntaryKind),
        (justDeedFromVoluntary (isJust, k)).enactedVoluntarily = k.voluntaryAtTime) ∧
      (∀ (k : VoluntaryKind) (d : Deliberation) (a : Bool),
        (justDeedFromVoluntary (false, k) = .unjustAct) ↔ (voluntaryHarm (k, d, a)).isSome) := by
  decide

/-- `ΚανόνοςΤύπος`: universal rule vs particular (`rectifiesLaw`, Ε.10 1137b11-32). -/
inductive RuleForm where
  /-- `Καθόλου`. -/
  | universal
  /-- `ΠρὸςΤὰΠράγματα { ἐπανόρθωμα_νόμου }`. -/
  | particular (rectifiesLaw : Bool)
  deriving DecidableEq, Fintype

/-- `ΝόμουΜέτρον`: law, equity, decree, in Ε.10 1137b11-32 order. -/
inductive LawMeasure where
  /-- `Νόμος`. -/
  | law
  /-- `Ἐπιεικές`. -/
  | equity
  /-- `Ψήφισμα`. -/
  | decree
  deriving DecidableEq, Fintype

/-- Rule form to law, equity, or decree (Ε.10 1137b11-32). -/
-- ethica:begin lawMeasure
def lawMeasure : RuleForm → LawMeasure
  | .universal => .law
  | .particular true => .equity
  | .particular false => .decree
-- ethica:end lawMeasure

/-- Inverse map from law, equity, or decree to rule form. -/
def LawMeasure.ruleForm : LawMeasure → RuleForm
  | .law => .universal
  | .equity => .particular true
  | .decree => .particular false

/-- Whether the measure is universal (Ε.10 1137b13-14). -/
-- ethica:begin lawMeasureUniversal
def LawMeasure.universal : LawMeasure → Bool
  | .law => true
  | .equity => false
  | .decree => false
-- ethica:end lawMeasureUniversal

/-- Whether the measure rectifies universal law where it falls short (Ε.10 1137b26-27). -/
-- ethica:begin lawMeasureRectifiesLaw
def LawMeasure.rectifiesLaw : LawMeasure → Bool
  | .law => false
  | .equity => true
  | .decree => false
-- ethica:end lawMeasureRectifiesLaw

/-- Whether the measure is better than legal justice's universal-form error (Ε.10 1137b9-10,
1137b24-26). -/
-- ethica:begin lawMeasureBetterThanLegal
def LawMeasure.betterThanLegal : LawMeasure → Bool
  | .law => false
  | .equity => true
  | .decree => false
-- ethica:end lawMeasureBetterThanLegal

/-- Law, equity, and decree biject with `RuleForm`: law is uniquely universal, and equity
uniquely rectifies universal law and is better than legal justice's defect (Ε.10 1137b9-32). -/
theorem law_measure_division :
    (∀ f, (lawMeasure f).ruleForm = f) ∧
      (∀ m, lawMeasure m.ruleForm = m) ∧
      Fintype.card LawMeasure = 3 ∧
      (∀ m : LawMeasure, m.universal = true ↔ m = .law) ∧
      (∀ m : LawMeasure, m.rectifiesLaw = true ↔ m = .equity) ∧
      (∀ m : LawMeasure, m.betterThanLegal = true ↔ m = .equity) := by
  decide

/-! ## Kinds of practical wisdom and discerning practical faculties (Ζ.8, Ζ.10-11) -/

/-- `ΠολιτικῆςΜέρος`: deliberative vs judicial particular political wisdom (Ζ.8 1141b32-33). -/
inductive PoliticalBranch where
  /-- `Βουλευτική`. -/
  | deliberative
  /-- `Δικαστική`. -/
  | judicial
  deriving DecidableEq, Fintype

/-- `ΠολιτικῆςΤάξις`: architectonic vs particular political wisdom (Ζ.8 1141b24-33). -/
inductive PoliticalRank where
  /-- `Ἀρχιτεκτονική`. -/
  | architectonic
  /-- `ΚαθἝκαστα`. -/
  | particular (branch : PoliticalBranch)
  deriving DecidableEq, Fintype

/-- `ΦρονήσεωςΠεδίον`: individual, household, or polis domain (Ζ.8 1141b24-33). -/
inductive PhronesisDomain where
  /-- `ΠερὶἝνα`. -/
  | individual
  /-- `ΠερὶΟἶκον`. -/
  | household
  /-- `ΠερὶΠόλιν`. -/
  | polis (rank : PoliticalRank)
  deriving DecidableEq, Fintype

/-- `ΦρονήσεωςΕἶδος`: the five kinds of practical wisdom in Ζ.8 1141b29-33 order. -/
inductive PhronesisKind where
  /-- `ΠερὶΑὑτόν`. -/
  | self
  /-- `Οἰκονομία`. -/
  | household
  /-- `Νομοθεσία`. -/
  | legislative
  /-- `Βουλευτική`. -/
  | deliberative
  /-- `Δικαστική`. -/
  | judicial
  deriving DecidableEq, Fintype

/-- Domain to kind of practical wisdom (Ζ.8 1141b24-33). -/
-- ethica:begin phronesisKind
def phronesisKind : PhronesisDomain → PhronesisKind
  | .individual => .self
  | .household => .household
  | .polis .architectonic => .legislative
  | .polis (.particular .deliberative) => .deliberative
  | .polis (.particular .judicial) => .judicial
-- ethica:end phronesisKind

/-- Inverse map from kind of practical wisdom to domain. -/
def PhronesisKind.domain : PhronesisKind → PhronesisDomain
  | .self => .individual
  | .household => .household
  | .legislative => .polis .architectonic
  | .deliberative => .polis (.particular .deliberative)
  | .judicial => .polis (.particular .judicial)

/-- Intellectual state shared by all five kinds of practical wisdom (Ζ.8 1141b23-24). -/
-- ethica:begin phronesisKindState
def PhronesisKind.state : PhronesisKind → IntellectualState
  | .self => .practicalWisdom
  | .household => .practicalWisdom
  | .legislative => .practicalWisdom
  | .deliberative => .practicalWisdom
  | .judicial => .practicalWisdom
-- ethica:end phronesisKindState

/-- Whether the kind concerns the polis (Ζ.8 1141b24-25, 1141b32-33). -/
-- ethica:begin phronesisKindAboutPolis
def PhronesisKind.aboutPolis : PhronesisKind → Bool
  | .self => false
  | .household => false
  | .legislative => true
  | .deliberative => true
  | .judicial => true
-- ethica:end phronesisKindAboutPolis

/-- Whether the kind is architectonic political wisdom (Ζ.8 1141b24-25). -/
-- ethica:begin phronesisKindArchitectonic
def PhronesisKind.architectonic : PhronesisKind → Bool
  | .self => false
  | .household => false
  | .legislative => true
  | .deliberative => false
  | .judicial => false
-- ethica:end phronesisKindArchitectonic

/-- Whether the kind is particular political wisdom (Ζ.8 1141b25-28, 1141b32-33). -/
-- ethica:begin phronesisKindParticularPolitical
def PhronesisKind.particularPolitical : PhronesisKind → Bool
  | .self => false
  | .household => false
  | .legislative => false
  | .deliberative => true
  | .judicial => true
-- ethica:end phronesisKindParticularPolitical

/-- The five kinds of practical wisdom biject with `PhronesisDomain`, share the same intellectual
state (`practicalWisdom`, the unique virtue of `calculative`), and partition polis-concerning kinds
into architectonic (`legislative`) and particular (`deliberative`, `judicial`) (Ζ.8 1141b23-33). -/
theorem phronesis_kind_division :
    (∀ d, (phronesisKind d).domain = d) ∧
      (∀ k, phronesisKind k.domain = k) ∧
      Fintype.card PhronesisKind = 5 ∧
      (∀ k : PhronesisKind, k.state = .practicalWisdom ∧ k.state.virtueOfPart = some .calculative) ∧
      (∀ k : PhronesisKind, k.aboutPolis = (k.architectonic || k.particularPolitical)) ∧
      (∀ k : PhronesisKind, !(k.architectonic && k.particularPolitical)) ∧
      (∀ k : PhronesisKind, k.architectonic = true ↔ k = .legislative) := by
  decide

/-- `ΚριτικῆςΠεδίον`: proper sphere of the two critical-only faculties (Ζ.10 1143a14-15, Ζ.11
1143a19-20). -/
inductive CriticalSphere where
  /-- `ΠερὶὯνἩΦρόνησις`. -/
  | sphereOfPhronesis
  /-- `ΤοῦἘπιεικοῦς`. -/
  | ofEquitable
  deriving DecidableEq, Fintype

/-- `ΠρακτικῆςἜργον`: imperative vs critical-only work (Ζ.10 1143a8-10, Ζ.11 1143a19-20). -/
inductive PracticalWork where
  /-- `Ἐπιτακτική`. -/
  | imperative
  /-- `ΚριτικὴΜόνον`. -/
  | criticalOnly (sphere : CriticalSphere)
  deriving DecidableEq, Fintype

/-- `ΠρακτικὴΔύναμις`: practical wisdom, comprehension, judgement, in Ζ.10-11 1143a6-35 order. -/
inductive PracticalFaculty where
  /-- `Φρόνησις`. -/
  | phronesis
  /-- `Σύνεσις`. -/
  | comprehension
  /-- `Γνώμη`. -/
  | judgement
  deriving DecidableEq, Fintype

/-- Work to practical faculty (Ζ.10 1143a8-15, Ζ.11 1143a19-24). -/
-- ethica:begin practicalFaculty
def practicalFaculty : PracticalWork → PracticalFaculty
  | .imperative => .phronesis
  | .criticalOnly .sphereOfPhronesis => .comprehension
  | .criticalOnly .ofEquitable => .judgement
-- ethica:end practicalFaculty

/-- Inverse map from practical faculty to practical work. -/
def PracticalFaculty.work : PracticalFaculty → PracticalWork
  | .phronesis => .imperative
  | .comprehension => .criticalOnly .sphereOfPhronesis
  | .judgement => .criticalOnly .ofEquitable

/-- Whether the faculty is imperative (Ζ.10 1143a8-9). -/
-- ethica:begin practicalFacultyImperative
def PracticalFaculty.imperative : PracticalFaculty → Bool
  | .phronesis => true
  | .comprehension => false
  | .judgement => false
-- ethica:end practicalFacultyImperative

/-- Whether the faculty is critical only (Ζ.10 1143a9-10, Ζ.11 1143a19-24). -/
-- ethica:begin practicalFacultyCriticalOnly
def PracticalFaculty.criticalOnly : PracticalFaculty → Bool
  | .phronesis => false
  | .comprehension => true
  | .judgement => true
-- ethica:end practicalFacultyCriticalOnly

/-- Whether the faculty concerns ultimates and particulars (Ζ.11 1143a28-35). -/
-- ethica:begin practicalFacultyOfUltimates
def PracticalFaculty.ofUltimates : PracticalFaculty → Bool
  | .phronesis => true
  | .comprehension => true
  | .judgement => true
-- ethica:end practicalFacultyOfUltimates

/-- Practical wisdom, comprehension, and judgement biject with `PracticalWork`: practical wisdom is
uniquely imperative, comprehension and judgement are critical only, and all three concern
ultimates and particulars (Ζ.10 1143a6-15, Ζ.11 1143a19-35). -/
theorem practical_faculty_division :
    (∀ w, (practicalFaculty w).work = w) ∧
      (∀ f, practicalFaculty f.work = f) ∧
      Fintype.card PracticalFaculty = 3 ∧
      (∀ f : PracticalFaculty, f.imperative = true ↔ f = .phronesis) ∧
      (∀ f : PracticalFaculty, f.criticalOnly = !f.imperative) ∧
      (∀ f : PracticalFaculty, f.ofUltimates = true) := by
  decide

/-! ## Utility friendship exchanges and concord (Θ.13, Ι.6) -/

/-- `ΔιαφοραὶΧρησίμου`: on stated terms (`deferred`) vs not on stated terms (Θ.13 1162b21-34). -/
inductive UtilityDifferentiae where
  /-- `ἘπὶῬητοῖς { εἰς_χρόνον }`. -/
  | onStatedTerms (deferred : Bool)
  /-- `ΟὐκἘπὶῬητοῖς`. -/
  | notOnStatedTerms
  deriving DecidableEq, Fintype

/-- `ΧρησίμουΦιλία`: commercial, more liberal, and character utility friendship, in Θ.13 1162b25-32
subdivision order (1162b22-23 introduces ethical before legal). -/
inductive UtilityFriendship where
  /-- `Ἀγοραία`. -/
  | commercial
  /-- `Ἐλευθεριωτέρα`. -/
  | moreLiberal
  /-- `Ἠθική`. -/
  | ethical
  deriving DecidableEq, Fintype

/-- Differentiae to utility friendship kind (Θ.13 1162b25-32). -/
-- ethica:begin utilityFriendship
def utilityFriendship : UtilityDifferentiae → UtilityFriendship
  | .onStatedTerms false => .commercial
  | .onStatedTerms true => .moreLiberal
  | .notOnStatedTerms => .ethical
-- ethica:end utilityFriendship

/-- Inverse map from utility friendship kind to differentiae. -/
def UtilityFriendship.differentiae : UtilityFriendship → UtilityDifferentiae
  | .commercial => .onStatedTerms false
  | .moreLiberal => .onStatedTerms true
  | .ethical => .notOnStatedTerms

/-- Common friendship species shared by all three utility kinds (Θ.13 1162b21-23). -/
-- ethica:begin utilityFriendshipKind
def UtilityFriendship.friendshipKind : UtilityFriendship → FriendshipKind
  | .commercial => .utility
  | .moreLiberal => .utility
  | .ethical => .utility
-- ethica:end utilityFriendshipKind

/-- Whether the utility friendship is legal (Θ.13 1162b22-27). -/
-- ethica:begin utilityFriendshipLegal
def UtilityFriendship.legal : UtilityFriendship → Bool
  | .commercial => true
  | .moreLiberal => true
  | .ethical => false
-- ethica:end utilityFriendshipLegal

/-- Whether the exchange is on stated terms (Θ.13 1162b25-31). -/
-- ethica:begin utilityFriendshipOnStatedTerms
def UtilityFriendship.onStatedTerms : UtilityFriendship → Bool
  | .commercial => true
  | .moreLiberal => true
  | .ethical => false
-- ethica:end utilityFriendshipOnStatedTerms

/-- Whether the exchange carries friendly deferral (Θ.13 1162b26-29). -/
-- ethica:begin utilityFriendshipHasDeferral
def UtilityFriendship.hasDeferral : UtilityFriendship → Bool
  | .commercial => false
  | .moreLiberal => true
  | .ethical => false
-- ethica:end utilityFriendshipHasDeferral

/-- The three utility friendship kinds biject with `UtilityDifferentiae`, all belong to `.utility`,
legal coincides with stated terms, and `.moreLiberal` is uniquely the legal form with friendly
deferral (Θ.13 1162b21-34). -/
theorem utility_friendship_division :
    (∀ d, (utilityFriendship d).differentiae = d) ∧
      (∀ u, utilityFriendship u.differentiae = u) ∧
      Fintype.card UtilityFriendship = 3 ∧
      (∀ u : UtilityFriendship, u.friendshipKind = .utility) ∧
      (∀ u : UtilityFriendship, u.legal = u.onStatedTerms) ∧
      (∀ u : UtilityFriendship, u.hasDeferral = true ↔ u = .moreLiberal) ∧
      (∀ u : UtilityFriendship, u.hasDeferral = true → u.legal = true) := by
  decide

/-- `ΠρακτικὴΣχέσις`: practical agreement without shared action, concord with shared choice and
action, or faction (Ι.6 1167a26-b4). -/
inductive PracticalRelation where
  /-- `ἌνευΚοινῆςΠράξεως`. -/
  | withoutSharedAction
  /-- `ΚοινὴΠροαίρεσιςΚαὶΠρᾶξις`. -/
  | sharedChoiceAndAction
  /-- `ἙκάτεροςἙαυτόν`. -/
  | eachForSelf
  deriving DecidableEq, Fintype

/-- `ΔιαφοραὶὉμογνωμοσύνης`: non-practical vs practical relation (Ι.6 1167a22-b4). -/
inductive AgreementDifferentiae where
  /-- `ΟὐΠρακτική`. -/
  | nonPractical
  /-- `ΠερὶΠρακτά`. -/
  | practical (relation : PracticalRelation)
  deriving DecidableEq, Fintype

/-- `ὉμογνωμοσύνηςΕἶδος`: shared belief, practical agreement without shared action, concord, and
faction (Ι.6 1167a22-b16). -/
inductive AgreementKind where
  /-- `Ὁμοδοξία`. -/
  | sharedBelief
  /-- `Ὁμογνωμοσύνη`. -/
  | practicalAgreement
  /-- `Ὁμόνοια`. -/
  | concord
  /-- `Στάσις`. -/
  | faction
  deriving DecidableEq, Fintype

/-- Differentiae to agreement kind (Ι.6 1167a22-b4). -/
-- ethica:begin agreementKind
def agreementKind : AgreementDifferentiae → AgreementKind
  | .nonPractical => .sharedBelief
  | .practical .withoutSharedAction => .practicalAgreement
  | .practical .sharedChoiceAndAction => .concord
  | .practical .eachForSelf => .faction
-- ethica:end agreementKind

/-- Inverse map from agreement kind to differentiae. -/
def AgreementKind.differentiae : AgreementKind → AgreementDifferentiae
  | .sharedBelief => .nonPractical
  | .practicalAgreement => .practical .withoutSharedAction
  | .concord => .practical .sharedChoiceAndAction
  | .faction => .practical .eachForSelf

/-- Whether the agreement concerns practical and expedient matters (Ι.6 1167a26-30). -/
-- ethica:begin agreementAboutPractical
def AgreementKind.aboutPractical : AgreementKind → Bool
  | .sharedBelief => false
  | .practicalAgreement => true
  | .concord => true
  | .faction => true
-- ethica:end agreementAboutPractical

/-- Whether both parties will the same outcome in the same bearer (Ι.6 1167a34-b2). -/
-- ethica:begin agreementInSameSubject
def AgreementKind.inSameSubject : AgreementKind → Bool
  | .sharedBelief => false
  | .practicalAgreement => true
  | .concord => true
  | .faction => false
-- ethica:end agreementInSameSubject

/-- Whether both parties share choice and carry out common decisions (Ι.6 1167a27-28). -/
-- ethica:begin agreementSharedChoiceAndAction
def AgreementKind.sharedChoiceAndAction : AgreementKind → Bool
  | .sharedBelief => false
  | .practicalAgreement => false
  | .concord => true
  | .faction => false
-- ethica:end agreementSharedChoiceAndAction

/-- Whether the agreement is political friendship (Ι.6 1167a26-b4). -/
-- ethica:begin agreementPoliticalFriendship
def AgreementKind.politicalFriendship : AgreementKind → Bool
  | .sharedBelief => false
  | .practicalAgreement => false
  | .concord => true
  | .faction => false
-- ethica:end agreementPoliticalFriendship

/-- Shared belief, practical agreement without shared action, concord, and faction biject with
`AgreementDifferentiae`: practical agreement in the same bearer without shared choice and action is
not concord, and concord requires all three conditions together (Ι.6 1167a22-b4). -/
theorem agreement_kind_division :
    (∀ d, (agreementKind d).differentiae = d) ∧
      (∀ a, agreementKind a.differentiae = a) ∧
      Fintype.card AgreementKind = 4 ∧
      AgreementKind.practicalAgreement.aboutPractical = true ∧
      AgreementKind.practicalAgreement.inSameSubject = true ∧
      AgreementKind.practicalAgreement.politicalFriendship = false ∧
      (∀ a : AgreementKind, a.politicalFriendship = true ↔ a = .concord) ∧
      (∀ a : AgreementKind,
        a.politicalFriendship = (a.aboutPractical && a.inSameSubject && a.sharedChoiceAndAction)) ∧
      (∀ a : AgreementKind, a.aboutPractical = false ↔ a = .sharedBelief) := by
  decide

/-! ## Choice, desire, opinion, and deliberation (Γ.2-3) -/

/-- `ἈλόγουὌρεξις`: appetite for pleasant/painful vs spirit (Γ.2 1111b12-19). -/
inductive NonRationalDesire where
  /-- `ἩδέοςΚαὶἘπιλύπου`. -/
  | pleasantAndPainful
  /-- `ΔιὰΘυμόν`. -/
  | spirit
  deriving DecidableEq, Fintype

/-- `ΔιαφοραὶὈρέξεως`: non-rational sharing, wish's ends/impossibles, deliberative desire (Γ.2 1111b10-30, Γ.3 1113a9-14). -/
inductive DesireDifferentiae where
  /-- `ΚοινὸνἈλόγων`. -/
  | sharedWithNonRational (kind : NonRationalDesire)
  /-- `ΤοῦΤέλουςΚαὶἈδυνάτων`. -/
  | endAndImpossibles
  /-- `ΒουλευτικὴΤῶνἘφἩμῖν`. -/
  | deliberativeUpToUs
  deriving DecidableEq, Fintype

/-- `ὈρέξεωςΕἶδος`: appetite, spirit, wish, choice, in Γ.2 1111b10-30 order. -/
inductive DesireKind where
  /-- `Ἐπιθυμία`. -/
  | appetite
  /-- `Θυμός`. -/
  | spirit
  /-- `Βούλησις`. -/
  | wish
  /-- `Προαίρεσις`. -/
  | choice
  deriving DecidableEq, Fintype

/-- Differentiae to desire kind (Γ.2 1111b10-30, Γ.3 1113a9-14). -/
-- ethica:begin desireKind
def desireKind : DesireDifferentiae → DesireKind
  | .sharedWithNonRational .pleasantAndPainful => .appetite
  | .sharedWithNonRational .spirit => .spirit
  | .endAndImpossibles => .wish
  | .deliberativeUpToUs => .choice
-- ethica:end desireKind

/-- Inverse map from desire kind to differentiae. -/
def DesireKind.differentiae : DesireKind → DesireDifferentiae
  | .appetite => .sharedWithNonRational .pleasantAndPainful
  | .spirit => .sharedWithNonRational .spirit
  | .wish => .endAndImpossibles
  | .choice => .deliberativeUpToUs

/-- Whether the desire is stated in Γ.2 1111b12-13 to be shared with non-rational animals. -/
-- ethica:begin desireSharedWithNonRational
def DesireKind.sharedWithNonRational : DesireKind → Option Bool
  | .appetite => some true
  | .spirit => some true
  | .wish => none
  | .choice => some false
-- ethica:end desireSharedWithNonRational

/-- Whether the desire is deliberative desire of what is up to us (Γ.3 1113a10-11). -/
-- ethica:begin desireDeliberative
def DesireKind.deliberative : DesireKind → Bool
  | .appetite => false
  | .spirit => false
  | .wish => false
  | .choice => true
-- ethica:end desireDeliberative

/-- Whether the desire admits impossible objects as explicitly contrasted in Γ.2 1111b20-23. -/
-- ethica:begin desireAdmitsImpossible
def DesireKind.admitsImpossible : DesireKind → Option Bool
  | .appetite => none
  | .spirit => none
  | .wish => some true
  | .choice => some false
-- ethica:end desireAdmitsImpossible

/-- The four kinds of desire biject with `DesireDifferentiae`: choice is uniquely deliberative
desire, wish uniquely is stated to admit impossibles while choice excludes them, appetite and
spirit are shared with non-rational animals while choice is not, and wish is left undecided on
non-rational sharing in Γ.2 1111b12-30 (Γ.2 1111b10-30, Γ.3 1113a9-14). -/
theorem desire_kind_division :
    (∀ d, (desireKind d).differentiae = d) ∧
      (∀ k, desireKind k.differentiae = k) ∧
      Fintype.card DesireKind = 4 ∧
      (∀ k : DesireKind, k.deliberative = true ↔ k = .choice) ∧
      (∀ k : DesireKind, k.admitsImpossible = some true ↔ k = .wish) ∧
      (∀ k : DesireKind, k.admitsImpossible = some false ↔ k = .choice) ∧
      (∀ k : DesireKind, k.sharedWithNonRational = some true ↔ k = .appetite ∨ k = .spirit) ∧
      (∀ k : DesireKind, k.sharedWithNonRational = some false ↔ k = .choice) := by
  decide

/-- `ΔιαιρέσεωςΚριτήριον`: truth/falsity vs good/bad (Γ.2 1111b33-34). -/
inductive DivisionCriterion where
  /-- `ΤῷΨευδεῖΚαὶἈληθεῖ`. -/
  | truthAndFalsity
  /-- `ΤῷΚακῷΚαὶἈγαθῷ`. -/
  | goodAndBad
  deriving DecidableEq, Fintype

/-- `ΠροαίρεσιςΚαὶΔόξα`: opinion vs choice, in Γ.2 1111b30-34 order. -/
inductive ChoiceOrOpinion where
  /-- `Δόξα`. -/
  | opinion
  /-- `Προαίρεσις`. -/
  | choice
  deriving DecidableEq, Fintype

/-- Criterion to opinion or choice (Γ.2 1111b33-34). -/
-- ethica:begin choiceOrOpinion
def choiceOrOpinion : DivisionCriterion → ChoiceOrOpinion
  | .truthAndFalsity => .opinion
  | .goodAndBad => .choice
-- ethica:end choiceOrOpinion

/-- Inverse map from opinion or choice to criterion. -/
def ChoiceOrOpinion.criterion : ChoiceOrOpinion → DivisionCriterion
  | .opinion => .truthAndFalsity
  | .choice => .goodAndBad

/-- Whether the kind is divided by truth and falsity (Γ.2 1111b33-34). -/
-- ethica:begin choiceOrOpinionDividedByTruth
def ChoiceOrOpinion.dividedByTruth : ChoiceOrOpinion → Bool
  | .opinion => true
  | .choice => false
-- ethica:end choiceOrOpinionDividedByTruth

/-- Whether choosing/opining thus gives us our character (Γ.2 1112a1-3). -/
-- ethica:begin choiceOrOpinionShapesCharacter
def ChoiceOrOpinion.shapesCharacter : ChoiceOrOpinion → Bool
  | .opinion => false
  | .choice => true
-- ethica:end choiceOrOpinionShapesCharacter

/-- Opinion and choice biject with `DivisionCriterion` and are opposed on truth/falsity versus
shaping character (Γ.2 1111b30-1112a3). -/
theorem choice_or_opinion_division :
    (∀ c, (choiceOrOpinion c).criterion = c) ∧
      (∀ x, choiceOrOpinion x.criterion = x) ∧
      Fintype.card ChoiceOrOpinion = 2 ∧
      (∀ x : ChoiceOrOpinion, x.dividedByTruth = true ↔ x = .opinion) ∧
      (∀ x : ChoiceOrOpinion, x.shapesCharacter = !x.dividedByTruth) := by
  decide

/-- `ΔιαφοραὶΒουλευτοῦ`: the five Γ.3 classes relative to deliberation (Γ.3 1112a21-1113a2). -/
inductive DeliberationDifferentiae where
  /-- `ΟὐΔιἩμῶν`. -/
  | notThroughUs
  /-- `ἈκριβὴςΚαὶΑὐτάρκης`. -/
  | exactScience
  /-- `ΤέλοςΚείμενον`. -/
  | positedEnd
  /-- `ΠρὸςΤὸΤέλοςΔιἩμῶν`. -/
  | meansThroughUs
  /-- `Αἰσθήσεως`. -/
  | ofPerception
  deriving DecidableEq, Fintype

/-- `ΠρᾶγμαΒουλῆς`: excluded classes and the deliberable in Γ.3 1112a21-1113a2 order. -/
inductive DeliberationObject where
  /-- `ΜὴΔιἩμῶν`. -/
  | notThroughUs
  /-- `ἈκριβὴςἘπιστήμη`. -/
  | exactScience
  /-- `Τέλος`. -/
  | endItself
  /-- `Βουλευτόν`. -/
  | deliberable
  /-- `ΚαθἝκαστονΑἰσθητόν`. -/
  | perceptualParticular
  deriving DecidableEq, Fintype

/-- Differentiae to deliberation object class (Γ.3 1112a21-1113a2). -/
-- ethica:begin deliberationObject
def deliberationObject : DeliberationDifferentiae → DeliberationObject
  | .notThroughUs => .notThroughUs
  | .exactScience => .exactScience
  | .positedEnd => .endItself
  | .meansThroughUs => .deliberable
  | .ofPerception => .perceptualParticular
-- ethica:end deliberationObject

/-- Inverse map from deliberation object class to differentiae. -/
def DeliberationObject.differentiae : DeliberationObject → DeliberationDifferentiae
  | .notThroughUs => .notThroughUs
  | .exactScience => .exactScience
  | .endItself => .positedEnd
  | .deliberable => .meansThroughUs
  | .perceptualParticular => .ofPerception

/-- Whether a sensible person deliberates about this class (Γ.3 1112a19-b15, 1112b33-1113a2). -/
-- ethica:begin deliberationObjectDeliberable
def DeliberationObject.isDeliberable : DeliberationObject → Bool
  | .notThroughUs => false
  | .exactScience => false
  | .endItself => false
  | .deliberable => true
  | .perceptualParticular => false
-- ethica:end deliberationObjectDeliberable

/-- Whether the class belongs to perception rather than deliberation (Γ.3 1112b34-1113a2). -/
-- ethica:begin deliberationObjectOfPerception
def DeliberationObject.ofPerception : DeliberationObject → Bool
  | .notThroughUs => false
  | .exactScience => false
  | .endItself => false
  | .deliberable => false
  | .perceptualParticular => true
-- ethica:end deliberationObjectOfPerception

/-- The five Γ.3 classes biject with `DeliberationDifferentiae`: uncertain means within our power
are uniquely deliberable, and perceptual particulars uniquely belong to perception (Γ.3
1112a21-1113a2). -/
theorem deliberation_object_division :
    (∀ d, (deliberationObject d).differentiae = d) ∧
      (∀ o, deliberationObject o.differentiae = o) ∧
      Fintype.card DeliberationObject = 5 ∧
      (∀ o : DeliberationObject, o.isDeliberable = true ↔ o = .deliberable) ∧
      (∀ o : DeliberationObject, o.ofPerception = true ↔ o = .perceptualParticular) := by
  decide

/-! ## True courage and the five likenesses of courage (Γ.8) -/

/-- `ἈνδρείαςΑἰτία`: what moves genuine courage and each of the five apparent modes (Γ.8
1116a15-1117a28). -/
inductive CourageCause where
  /-- `ΤὸΚαλόν`. -/
  | theNoble
  /-- `ΑἰδὼςἪἈνάγκη`. -/
  | shameOrCompulsion
  /-- `Ἐμπειρία`. -/
  | experience
  /-- `Θυμός`. -/
  | spirit
  /-- `ΤὸΕὔελπι`. -/
  | sanguine
  /-- `Ἄγνοια`. -/
  | ignorance
  deriving DecidableEq, Fintype

/-- `ἈνδρείαςΤρόπος`: genuine courage and the five apparent modes in Γ.8 1116a15-1117a28 order. -/
inductive CourageMode where
  /-- `Ἀνδρεία`. -/
  | courage
  /-- `Πολιτική`. -/
  | citizen
  /-- `Ἐμπειρία`. -/
  | experience
  /-- `Θυμός`. -/
  | spirit
  /-- `Εὐέλπιδες`. -/
  | sanguine
  /-- `Ἀγνοοῦντες`. -/
  | ignorant
  deriving DecidableEq, Fintype

/-- Cause to courage mode (Γ.8 1116a15-1117a28). -/
-- ethica:begin courageMode
def courageMode : CourageCause → CourageMode
  | .theNoble => .courage
  | .shameOrCompulsion => .citizen
  | .experience => .experience
  | .spirit => .spirit
  | .sanguine => .sanguine
  | .ignorance => .ignorant
-- ethica:end courageMode

/-- Inverse map from courage mode to cause. -/
def CourageMode.cause : CourageMode → CourageCause
  | .courage => .theNoble
  | .citizen => .shameOrCompulsion
  | .experience => .experience
  | .spirit => .spirit
  | .sanguine => .sanguine
  | .ignorant => .ignorance

/-- Whether the mode is genuine courage for the sake of the noble (Γ.8 1116a15-17, 1116b2-3). -/
-- ethica:begin courageModeProper
def CourageMode.isProperCourage : CourageMode → Bool
  | .courage => true
  | .citizen => false
  | .experience => false
  | .spirit => false
  | .sanguine => false
  | .ignorant => false
-- ethica:end courageModeProper

/-- Whether the mode most resembles genuine courage among the five likenesses (Γ.8 1116a17). -/
-- ethica:begin courageModeMostLike
def CourageMode.mostLikeCourage : CourageMode → Bool
  | .courage => false
  | .citizen => true
  | .experience => false
  | .spirit => false
  | .sanguine => false
  | .ignorant => false
-- ethica:end courageModeMostLike

/-- Whether the mode is the most natural likeness of courage (Γ.8 1117a4-5). -/
-- ethica:begin courageModeMostNatural
def CourageMode.mostNatural : CourageMode → Bool
  | .courage => false
  | .citizen => false
  | .experience => false
  | .spirit => true
  | .sanguine => false
  | .ignorant => false
-- ethica:end courageModeMostNatural

/-- Genuine courage and the five apparent modes biject with `CourageCause`: genuine courage is
uniquely proper, citizen courage is uniquely most like it, and spirit is uniquely most natural
(Γ.8 1116a15-1117a28). -/
theorem courage_mode_division :
    (∀ c, (courageMode c).cause = c) ∧
      (∀ m, courageMode m.cause = m) ∧
      Fintype.card CourageMode = 6 ∧
      (∀ m : CourageMode, m.isProperCourage = true ↔ m = .courage) ∧
      (∀ m : CourageMode, m.mostLikeCourage = true ↔ m = .citizen) ∧
      (∀ m : CourageMode, m.mostNatural = true ↔ m = .spirit) := by
  decide

/-- `ΔιαφοραὶΠολιτικῆς`: shame/honour vs fear/pain under compulsion (Γ.8 1116a27-b3). -/
inductive CitizenCourageDifferentiae where
  /-- `ΑἰδὼςΚαὶΤιμή`. -/
  | shameAndHonour
  /-- `ΦόβοςΚαὶΛυπηρόν`. -/
  | fearAndPain
  deriving DecidableEq, Fintype

/-- `ΠολιτικῆςἈνδρείαςΕἶδος`: citizen courage through shame vs through rulers' compulsion (Γ.8
1116a17-b3). -/
inductive CitizenCourage where
  /-- `ΔιΑἰδῶ`. -/
  | throughShame
  /-- `ΔιἈνάγκην`. -/
  | throughCompulsion
  deriving DecidableEq, Fintype

/-- Differentiae to citizen courage kind (Γ.8 1116a27-b3). -/
-- ethica:begin citizenCourage
def citizenCourage : CitizenCourageDifferentiae → CitizenCourage
  | .shameAndHonour => .throughShame
  | .fearAndPain => .throughCompulsion
-- ethica:end citizenCourage

/-- Inverse map from citizen courage kind to differentiae. -/
def CitizenCourage.differentiae : CitizenCourage → CitizenCourageDifferentiae
  | .throughShame => .shameAndHonour
  | .throughCompulsion => .fearAndPain

/-- Whether citizen courage acts through shame and avoidance of the shameful (Γ.8 1116a27-32). -/
-- ethica:begin citizenCourageByShame
def CitizenCourage.byShame : CitizenCourage → Bool
  | .throughShame => true
  | .throughCompulsion => false
-- ethica:end citizenCourageByShame

/-- Whether the subtype most resembles genuine courage (Γ.8 1116a27-29). -/
-- ethica:begin citizenCourageMostLike
def CitizenCourage.mostLikeCourage : CitizenCourage → Bool
  | .throughShame => true
  | .throughCompulsion => false
-- ethica:end citizenCourageMostLike

/-- Strict superiority of shame-driven over compelled citizen courage (Γ.8 1116a29-32). -/
-- ethica:begin citizenCourageBetter
def CitizenCourage.better : CitizenCourage × CitizenCourage → Bool
  | (.throughShame, .throughShame) => false
  | (.throughShame, .throughCompulsion) => true
  | (.throughCompulsion, .throughShame) => false
  | (.throughCompulsion, .throughCompulsion) => false
-- ethica:end citizenCourageBetter

/-- The two forms of citizen courage biject with `CitizenCourageDifferentiae`: shame-driven citizen
courage is strictly better than compelled fear and alone most resembles genuine courage (Γ.8
1116a17-b3). -/
theorem citizen_courage_division :
    (∀ d, (citizenCourage d).differentiae = d) ∧
      (∀ c, citizenCourage c.differentiae = c) ∧
      Fintype.card CitizenCourage = 2 ∧
      (∀ c : CitizenCourage, c.mostLikeCourage = c.byShame) ∧
      (∀ a b : CitizenCourage, CitizenCourage.better (a, b) = true ↔ a = .throughShame ∧ b = .throughCompulsion) ∧
      (∀ a : CitizenCourage, CitizenCourage.better (a, a) = false) := by
  decide

/-! ## Unqualified vs qualified acrasia and desire genera (Η.4) -/

/-- `ἈκρασίαςΠεδίον`: necessary bodily pleasures vs non-necessary goods or anger (Η.4
1147b23-35, 1148b10-14). -/
inductive AcrasiaSphere where
  /-- `ἈναγκαῖαΣωματικά`. -/
  | necessaryBodily
  /-- `ΟὐκἈναγκαῖαἪΘυμός`. -/
  | nonNecessaryOrSpirit
  deriving DecidableEq, Fintype

/-- `ἈκρασίαςΛέξις`: unqualified acrasia vs acrasia by addition, in Η.4 1147b20-1148b14 order. -/
inductive AcrasiaQualification where
  /-- `Ἁπλῶς`. -/
  | unqualified
  /-- `ΚατὰΠρόσθεσιν`. -/
  | byAddition
  deriving DecidableEq, Fintype

/-- Sphere to acrasia qualification (Η.4 1147b20-1148b14). -/
-- ethica:begin acrasiaQualification
def acrasiaQualification : AcrasiaSphere → AcrasiaQualification
  | .necessaryBodily => .unqualified
  | .nonNecessaryOrSpirit => .byAddition
-- ethica:end acrasiaQualification

/-- Inverse map from acrasia qualification to sphere. -/
def AcrasiaQualification.sphere : AcrasiaQualification → AcrasiaSphere
  | .unqualified => .necessaryBodily
  | .byAddition => .nonNecessaryOrSpirit

/-- Whether acrasia is spoken of without qualification (Η.4 1148a10-11, 1148b10-12). -/
-- ethica:begin acrasiaUnqualified
def AcrasiaQualification.isUnqualified : AcrasiaQualification → Bool
  | .unqualified => true
  | .byAddition => false
-- ethica:end acrasiaUnqualified

/-- Whether acrasia is spoken of by likeness and addition (Η.4 1147b34-35, 1148b12-14). -/
-- ethica:begin acrasiaByLikeness
def AcrasiaQualification.byLikeness : AcrasiaQualification → Bool
  | .unqualified => false
  | .byAddition => true
-- ethica:end acrasiaByLikeness

/-- Whether the sphere is the same as temperance and self-indulgence (Η.4 1148b10-12). -/
-- ethica:begin acrasiaSameAsTemperance
def AcrasiaQualification.sameAsTemperance : AcrasiaQualification → Bool
  | .unqualified => true
  | .byAddition => false
-- ethica:end acrasiaSameAsTemperance

/-- Whether the excess is blamed not merely as an error but as a kind of vice (Η.4 1148a2-4). -/
-- ethica:begin acrasiaBlamedAsVice
def AcrasiaQualification.blamedAsVice : AcrasiaQualification → Bool
  | .unqualified => true
  | .byAddition => false
-- ethica:end acrasiaBlamedAsVice

/-- Unqualified and qualified acrasia biject with `AcrasiaSphere`: unqualified acrasia uniquely
shares the sphere of temperance and is blamed as a kind of vice, whereas qualified acrasia is
uniquely spoken of by likeness (Η.4 1147b20-1148b14). -/
theorem acrasia_qualification_division :
    (∀ s, (acrasiaQualification s).sphere = s) ∧
      (∀ q, acrasiaQualification q.sphere = q) ∧
      Fintype.card AcrasiaQualification = 2 ∧
      (∀ q : AcrasiaQualification, q.isUnqualified = true ↔ q = .unqualified) ∧
      (∀ q : AcrasiaQualification, q.byLikeness = true ↔ q = .byAddition) ∧
      (∀ q : AcrasiaQualification, q.sameAsTemperance = true ↔ q = .unqualified) ∧
      (∀ q : AcrasiaQualification, q.blamedAsVice = true ↔ q = .unqualified) := by
  decide

/-- `ἩδέοςΦύσις`: noble by genus, contrary, or intermediate (Η.4 1148a22-26). -/
inductive PleasureNature where
  /-- `ΤῷΓένειΚαλόν`. -/
  | nobleByGenus
  /-- `Ἐναντίον`. -/
  | contrary
  /-- `Μεταξύ`. -/
  | intermediate
  deriving DecidableEq, Fintype

/-- `ἩδέοςΓένος`: the three genera of desires and pleasures in Η.4 1148a22-26 order. -/
inductive PleasureGenus where
  /-- `ΚαλὰΚαὶΣπουδαῖα`. -/
  | nobleAndGood
  /-- `Ἐναντία`. -/
  | contrary
  /-- `Μεταξύ`. -/
  | intermediate
  deriving DecidableEq, Fintype

/-- Nature to pleasure genus (Η.4 1148a22-26). -/
-- ethica:begin pleasureGenus
def pleasureGenus : PleasureNature → PleasureGenus
  | .nobleByGenus => .nobleAndGood
  | .contrary => .contrary
  | .intermediate => .intermediate
-- ethica:end pleasureGenus

/-- Inverse map from pleasure genus to nature. -/
def PleasureGenus.nature : PleasureGenus → PleasureNature
  | .nobleAndGood => .nobleByGenus
  | .contrary => .contrary
  | .intermediate => .intermediate

/-- Whether the genus consists of things noble and serious in kind (Η.4 1148a22-23). -/
-- ethica:begin pleasureGenusNoble
def PleasureGenus.isNobleByGenus : PleasureGenus → Bool
  | .nobleAndGood => true
  | .contrary => false
  | .intermediate => false
-- ethica:end pleasureGenusNoble

/-- Whether people are not blamed simply for feeling, desiring, or loving them, as opposed to
manner or excess, as explicitly stated in Η.4 1148a26-b4. -/
-- ethica:begin pleasureGenusNotBlamedForDesiring
def PleasureGenus.notBlamedForDesiring : PleasureGenus → Option Bool
  | .nobleAndGood => some true
  | .contrary => none
  | .intermediate => some true
-- ethica:end pleasureGenusNotBlamedForDesiring

/-- The three genera of desires and pleasures biject with `PleasureNature`: only `nobleAndGood`
is noble by genus, and both `nobleAndGood` and `intermediate` are explicitly stated in Η.4
1148a26-b4 not to be blamed for mere desire (blame attaching rather to manner or excess) while
`contrary` is left undecided there. -/
theorem pleasure_genus_division :
    (∀ n, (pleasureGenus n).nature = n) ∧
      (∀ g, pleasureGenus g.nature = g) ∧
      Fintype.card PleasureGenus = 3 ∧
      (∀ g : PleasureGenus, g.isNobleByGenus = true ↔ g = .nobleAndGood) ∧
      (∀ g : PleasureGenus, g.notBlamedForDesiring = some true ↔ g = .nobleAndGood ∨ g = .intermediate) ∧
      (∀ g : PleasureGenus, g.notBlamedForDesiring = none ↔ g = .contrary) := by
  decide

/-! ## Reproachable and noble self-love (Ι.8) -/

/-- `ΔιαφοραὶΦιλαύτου`: allotting oneself the greater share of contested goods (money, honours,
bodily pleasures) as best versus allotting oneself the greater share of the noble (Ι.8
1168b15-30, 1169a18-35). -/
inductive SelfLoveDifferentiae where
  /-- `ΠλεῖονΤῶνΠεριμαχήτων`. -/
  | greaterShareContested
  /-- `ΠλεῖονΤοῦΚαλοῦ`. -/
  | greaterShareNoble
  deriving DecidableEq, Fintype

/-- `ΦιλαύτουΕἶδος`: reproachable vs noble self-love in Ι.8 1168b14-1169b1 order. -/
inductive SelfLoveKind where
  /-- `Ὀνειδιζόμενον`. -/
  | reproachable
  /-- `Σπουδαῖον`. -/
  | noble
  deriving DecidableEq, Fintype

/-- Differentiae to kind of self-love (Ι.8 1168b14-1169b1). -/
-- ethica:begin selfLoveKind
def selfLoveKind : SelfLoveDifferentiae → SelfLoveKind
  | .greaterShareContested => .reproachable
  | .greaterShareNoble => .noble
-- ethica:end selfLoveKind

/-- Inverse map from kind of self-love to differentiae. -/
def SelfLoveKind.differentiae : SelfLoveKind → SelfLoveDifferentiae
  | .reproachable => .greaterShareContested
  | .noble => .greaterShareNoble

/-- Which part of the soul (`ΨυχῆςΜόριον`, Α.13) each kind of self-love gratifies (Ι.8
1168b19-21, 1168b29-35). -/
-- ethica:begin selfLoveGratifiesPart
def SelfLoveKind.gratifiesPart : SelfLoveKind → SoulPart
  | .reproachable => .appetitive
  | .noble => .rational
-- ethica:end selfLoveGratifiesPart

/-- Whether this kind of self-love is justly reproached (Ι.8 1168b22-28). -/
-- ethica:begin selfLoveReproached
def SelfLoveKind.reproached : SelfLoveKind → Bool
  | .reproachable => true
  | .noble => false
-- ethica:end selfLoveReproached

/-- Whether this kind of self-love is praiseworthy (Ι.8 1169a6-8, 1169a31). -/
-- ethica:begin selfLovePraiseworthy
def SelfLoveKind.praiseworthy : SelfLoveKind → Bool
  | .reproachable => false
  | .noble => true
-- ethica:end selfLovePraiseworthy

/-- Whether this kind of self-love benefits others as well as oneself (Ι.8 1169a11-15). -/
-- ethica:begin selfLoveBenefitsOthers
def SelfLoveKind.benefitsOthers : SelfLoveKind → Bool
  | .reproachable => false
  | .noble => true
-- ethica:end selfLoveBenefitsOthers

/-- The two kinds of self-love biject with `SelfLoveDifferentiae` and bridge Ι.8 to Α.13's soul
parts: neither gratifies the vegetative part, both target parts that share in reason, noble
self-love uniquely gratifies the rational part, is praiseworthy, and benefits others, while
reproachable self-love uniquely gratifies the appetitive part and is reproached (Ι.8
1168b14-1169b1, Α.13 1102b28-1103a3). -/
theorem self_love_kind_division :
    (∀ d, (selfLoveKind d).differentiae = d) ∧
      (∀ s, selfLoveKind s.differentiae = s) ∧
      Fintype.card SelfLoveKind = 2 ∧
      (∀ s : SelfLoveKind, s.gratifiesPart ≠ .vegetative) ∧
      (∀ s : SelfLoveKind, s.gratifiesPart.sharesReason = true) ∧
      (∀ s : SelfLoveKind, s.gratifiesPart = .rational ↔ s = .noble) ∧
      (∀ s : SelfLoveKind, s.gratifiesPart = .appetitive ↔ s = .reproachable) ∧
      (∀ s : SelfLoveKind, s.reproached = true ↔ s = .reproachable) ∧
      (∀ s : SelfLoveKind, s.praiseworthy = true ↔ s = .noble) ∧
      (∀ s : SelfLoveKind, s.benefitsOthers = true ↔ s = .noble) := by
  decide

/-! ## Natural vs non-natural pleasures, brutish/morbid acrasia, and anger vs appetite (Η.5-6) -/

/-- `ΦυσικοῦΕὖρος`: unqualified vs relative to kinds of animals and humans (Η.5 1148b15-16). -/
inductive NaturalScope where
  /-- `Ἁπλῶς`. -/
  | unqualified
  /-- `ΚατὰΓένη`. -/
  | bySpecies
  deriving DecidableEq, Fintype

/-- `ΜὴΦύσειΑἰτία`: maiming, habit, or bad nature (Η.5 1148b17-18). -/
inductive NonNaturalCause where
  /-- `Πήρωσις`. -/
  | maiming
  /-- `Ἔθος`. -/
  | habit
  /-- `ΜοχθηρὰΦύσις`. -/
  | badNature
  deriving DecidableEq, Fintype

/-- `ἩδέοςΑἰτία`: natural vs non-natural source of pleasure (Η.5 1148b15-18). -/
inductive PleasureCause where
  /-- `Φύσει`. -/
  | natural (scope : NaturalScope)
  /-- `ΟὐΦύσει`. -/
  | nonNatural (cause : NonNaturalCause)
  deriving DecidableEq, Fintype

/-- `ΦυσικὸνἩδύ`: the five Η.5 1148b15-18 kinds of pleasant things in textual order. -/
inductive NaturalPleasure where
  /-- `ΦύσειἉπλῶς`. -/
  | naturallyUnqualified
  /-- `ΦύσειΚατὰΓένη`. -/
  | naturallyBySpecies
  /-- `ΔιὰΠηρώσεις`. -/
  | throughMaiming
  /-- `ΔιἜθη`. -/
  | throughHabit
  /-- `ΔιὰΜοχθηρὰςΦύσεις`. -/
  | throughBadNature
  deriving DecidableEq, Fintype

/-- Cause to natural/non-natural pleasure class (Η.5 1148b15-18). -/
-- ethica:begin naturalPleasure
def naturalPleasure : PleasureCause → NaturalPleasure
  | .natural .unqualified => .naturallyUnqualified
  | .natural .bySpecies => .naturallyBySpecies
  | .nonNatural .maiming => .throughMaiming
  | .nonNatural .habit => .throughHabit
  | .nonNatural .badNature => .throughBadNature
-- ethica:end naturalPleasure

/-- Inverse map from pleasure class to cause. -/
def NaturalPleasure.cause : NaturalPleasure → PleasureCause
  | .naturallyUnqualified => .natural .unqualified
  | .naturallyBySpecies => .natural .bySpecies
  | .throughMaiming => .nonNatural .maiming
  | .throughHabit => .nonNatural .habit
  | .throughBadNature => .nonNatural .badNature

/-- Whether the pleasant thing is pleasant by nature (Η.5 1148b15-17). -/
-- ethica:begin naturalPleasureIsNatural
def NaturalPleasure.isNatural : NaturalPleasure → Bool
  | .naturallyUnqualified => true
  | .naturallyBySpecies => true
  | .throughMaiming => false
  | .throughHabit => false
  | .throughBadNature => false
-- ethica:end naturalPleasureIsNatural

/-- Whether the pleasant thing is pleasant by nature without qualification (Η.5 1148b15-16). -/
-- ethica:begin naturalPleasureUnqualified
def NaturalPleasure.isNaturalUnqualified : NaturalPleasure → Bool
  | .naturallyUnqualified => true
  | .naturallyBySpecies => false
  | .throughMaiming => false
  | .throughHabit => false
  | .throughBadNature => false
-- ethica:end naturalPleasureUnqualified

/-- The five Η.5 1148b15-18 classes biject with `PleasureCause`: exactly the first two are by
nature and only the first is natural without qualification. -/
theorem natural_pleasure_division :
    (∀ c, (naturalPleasure c).cause = c) ∧
      (∀ p, naturalPleasure p.cause = p) ∧
      Fintype.card NaturalPleasure = 5 ∧
      (∀ p : NaturalPleasure, p.isNatural = true ↔ p = .naturallyUnqualified ∨ p = .naturallyBySpecies) ∧
      (∀ p : NaturalPleasure, p.isNaturalUnqualified = true ↔ p = .naturallyUnqualified) := by
  decide

/-- `ΤάξεωςΠηγή`: human self-indulgence, brutishness, or disease/impairment/morbid habit (Η.5
1148b17, 1148b24-34, 1149a16-20, Η.6 1149b26-30). -/
inductive AcrasiaRankSource where
  /-- `ἈνθρωπίνηἈκολασία`. -/
  | humanSelfIndulgence
  /-- `Θηριότης`. -/
  | brutishness
  /-- `ΝόσοςΠήρωσιςἪἜθος`. -/
  | diseaseImpairmentOrHabit
  deriving DecidableEq, Fintype

/-- `ἈκρασίαςΤάξις`: human, brutish, and morbid acrasia in Η.5 1149a16-18 / Η.6 1149b26-29 order. -/
inductive AcrasiaRank where
  /-- `Ἀνθρωπίνη`. -/
  | human
  /-- `Θηριώδης`. -/
  | brutish
  /-- `Νοσηματώδης`. -/
  | morbid
  deriving DecidableEq, Fintype

/-- Source to acrasia rank (Η.5 1149a16-20, Η.6 1149b26-30). -/
-- ethica:begin acrasiaRank
def acrasiaRank : AcrasiaRankSource → AcrasiaRank
  | .humanSelfIndulgence => .human
  | .brutishness => .brutish
  | .diseaseImpairmentOrHabit => .morbid
-- ethica:end acrasiaRank

/-- Inverse map from acrasia rank to source. -/
def AcrasiaRank.source : AcrasiaRank → AcrasiaRankSource
  | .human => .humanSelfIndulgence
  | .brutish => .brutishness
  | .morbid => .diseaseImpairmentOrHabit

/-- Whether acrasia of this rank is spoken of without qualification (Η.5 1149a18-20). -/
-- ethica:begin acrasiaRankUnqualified
def AcrasiaRank.isUnqualified : AcrasiaRank → Bool
  | .human => true
  | .brutish => false
  | .morbid => false
-- ethica:end acrasiaRankUnqualified

/-- Whether acrasia of this rank is spoken of only with qualification (Η.5 1149a16-20). -/
-- ethica:begin acrasiaRankByAddition
def AcrasiaRank.byAddition : AcrasiaRank → Bool
  | .human => false
  | .brutish => true
  | .morbid => true
-- ethica:end acrasiaRankByAddition

/-- Whether having the underlying state lies outside the bounds of human vice (Η.5 1148b34-1149a1). -/
-- ethica:begin acrasiaRankOutsideVice
def AcrasiaRank.outsideBoundsOfVice : AcrasiaRank → Bool
  | .human => false
  | .brutish => true
  | .morbid => true
-- ethica:end acrasiaRankOutsideVice

/-- The three ranks of acrasia biject with `AcrasiaRankSource`: only human acrasia is
unqualified, whereas brutish and morbid states are qualified and lie outside the bounds of human
vice (Η.5 1148b34-1149a20, Η.6 1149b26-30). -/
theorem acrasia_rank_division :
    (∀ s, (acrasiaRank s).source = s) ∧
      (∀ r, acrasiaRank r.source = r) ∧
      Fintype.card AcrasiaRank = 3 ∧
      (∀ r : AcrasiaRank, r.isUnqualified = true ↔ r = .human) ∧
      (∀ r : AcrasiaRank, r.byAddition = !r.isUnqualified) ∧
      (∀ r : AcrasiaRank, r.outsideBoundsOfVice = true ↔ r = .brutish ∨ r = .morbid) := by
  decide

/-- `ΠρὸςΛόγονὉρμή`: mishearing reason vs rushing to pleasure without reason (Η.6 1149a24-b3). -/
inductive ImpulseToReason where
  /-- `ΠαρακούειΛόγου`. -/
  | mishearsReason
  /-- `ἌνευΛόγουΠρὸςἩδύ`. -/
  | withoutReasonForPleasure
  deriving DecidableEq, Fintype

/-- `ΘυμοῦΚαὶἘπιθυμίαςἈκρασία`: acrasia of anger vs bodily appetite in Η.6 1149a24-25 order. -/
inductive SpiritOrAppetiteAcrasia where
  /-- `Θυμοῦ`. -/
  | spirit
  /-- `Ἐπιθυμίας`. -/
  | appetite
  deriving DecidableEq, Fintype

/-- Impulse relation to anger vs appetite acrasia (Η.6 1149a24-b26). -/
-- ethica:begin spiritOrAppetiteAcrasia
def spiritOrAppetiteAcrasia : ImpulseToReason → SpiritOrAppetiteAcrasia
  | .mishearsReason => .spirit
  | .withoutReasonForPleasure => .appetite
-- ethica:end spiritOrAppetiteAcrasia

/-- Inverse map from anger/appetite acrasia to impulse relation. -/
def SpiritOrAppetiteAcrasia.impulse : SpiritOrAppetiteAcrasia → ImpulseToReason
  | .spirit => .mishearsReason
  | .appetite => .withoutReasonForPleasure

/-- Whether the passion follows reason in a way (Η.6 1149b1). -/
-- ethica:begin spiritOrAppetiteFollowsReason
def SpiritOrAppetiteAcrasia.followsReasonSomehow : SpiritOrAppetiteAcrasia → Bool
  | .spirit => true
  | .appetite => false
-- ethica:end spiritOrAppetiteFollowsReason

/-- Whether the passion is plotting rather than open (Η.6 1149b13-18). -/
-- ethica:begin spiritOrAppetitePlotting
def SpiritOrAppetiteAcrasia.plotting : SpiritOrAppetiteAcrasia → Bool
  | .spirit => false
  | .appetite => true
-- ethica:end spiritOrAppetitePlotting

/-- Strict shamefulness comparison between bodily appetite and anger acrasia (Η.6 1149a24-25,
1149b2, 1149b23-24). -/
-- ethica:begin spiritOrAppetiteMoreShameful
def SpiritOrAppetiteAcrasia.moreShameful : SpiritOrAppetiteAcrasia × SpiritOrAppetiteAcrasia → Bool
  | (.spirit, .spirit) => false
  | (.spirit, .appetite) => false
  | (.appetite, .spirit) => true
  | (.appetite, .appetite) => false
-- ethica:end spiritOrAppetiteMoreShameful

/-- Anger and bodily-appetite acrasia biject with `ImpulseToReason`: anger uniquely follows reason
in a way and is not plotting, while bodily appetite is uniquely plotting and strictly more shameful
than anger (Η.6 1149a24-b26). -/
theorem spirit_or_appetite_acrasia_division :
    (∀ i, (spiritOrAppetiteAcrasia i).impulse = i) ∧
      (∀ x, spiritOrAppetiteAcrasia x.impulse = x) ∧
      Fintype.card SpiritOrAppetiteAcrasia = 2 ∧
      (∀ x : SpiritOrAppetiteAcrasia, x.followsReasonSomehow = true ↔ x = .spirit) ∧
      (∀ x : SpiritOrAppetiteAcrasia, x.plotting = true ↔ x = .appetite) ∧
      (∀ a b : SpiritOrAppetiteAcrasia,
        SpiritOrAppetiteAcrasia.moreShameful (a, b) = true ↔ a = .appetite ∧ b = .spirit) ∧
      (∀ a : SpiritOrAppetiteAcrasia, SpiritOrAppetiteAcrasia.moreShameful (a, a) = false) := by
  decide

/-! ## Craft vs virtue criteria and the three conditions of virtuous action (Β.4) -/

/-- `ΤοῦΕὖΤόπος`: whether goodness resides in the product itself or also in the agent's
disposition (Β.4 1105a26-b5). -/
inductive GoodnessLocus where
  /-- `ἘνΑὐτῷΤῷΓινομένῳ`. -/
  | inProductItself
  /-- `ΚαὶἘνΤῷΠράττοντι`. -/
  | alsoInAgent
  deriving DecidableEq, Fintype

/-- `ΤέχνηςΚαὶἈρετῆςΚριτήριον`: craft vs virtue criterion in Β.4 1105a26-b5 order. -/
inductive CraftOrVirtueCriterion where
  /-- `Τέχνη`. -/
  | craft
  /-- `Ἀρετή`. -/
  | virtue
  deriving DecidableEq, Fintype

/-- Locus of goodness to craft or virtue criterion (Β.4 1105a26-b5). -/
-- ethica:begin craftOrVirtueCriterion
def craftOrVirtueCriterion : GoodnessLocus → CraftOrVirtueCriterion
  | .inProductItself => .craft
  | .alsoInAgent => .virtue
-- ethica:end craftOrVirtueCriterion

/-- Inverse map from craft/virtue criterion to locus of goodness. -/
def CraftOrVirtueCriterion.locus : CraftOrVirtueCriterion → GoodnessLocus
  | .craft => .inProductItself
  | .virtue => .alsoInAgent

/-- Whether the products have their goodness in themselves (Β.4 1105a27-30). -/
-- ethica:begin craftOrVirtueInProduct
def CraftOrVirtueCriterion.goodInProductItself : CraftOrVirtueCriterion → Bool
  | .craft => true
  | .virtue => false
-- ethica:end craftOrVirtueInProduct

/-- Whether possessing and acting from the state requires choice for its own sake and firmness
beyond knowing (Β.4 1105a30-b5). -/
-- ethica:begin craftOrVirtueNeedsChoiceAndFirmness
def CraftOrVirtueCriterion.requiresChoiceAndFirmness : CraftOrVirtueCriterion → Bool
  | .craft => false
  | .virtue => true
-- ethica:end craftOrVirtueNeedsChoiceAndFirmness

/-- Craft and virtue criteria biject with `GoodnessLocus` and are opposed on product-only goodness
versus requiring choice for its own sake and firmness (Β.4 1105a26-b5). -/
theorem craft_or_virtue_criterion_division :
    (∀ l, (craftOrVirtueCriterion l).locus = l) ∧
      (∀ c, craftOrVirtueCriterion c.locus = c) ∧
      Fintype.card CraftOrVirtueCriterion = 2 ∧
      (∀ c : CraftOrVirtueCriterion, c.goodInProductItself = true ↔ c = .craft) ∧
      (∀ c : CraftOrVirtueCriterion, c.requiresChoiceAndFirmness = true ↔ c = .virtue) := by
  decide

/-- `ΠράττοντοςΔιάθεσις`: the three agent conditions of Β.4 1105a31-33. -/
inductive AgentConditionSource where
  /-- `Γνῶσις`. -/
  | knowledge
  /-- `ΠροαίρεσιςΔιΑὐτά`. -/
  | choiceForItsOwnSake
  /-- `ΒεβαίαἝξις`. -/
  | firmState
  deriving DecidableEq, Fintype

/-- `ἈρετῆςὍρος`: knowing, choosing for their own sake, and acting from a firm and unchangeable
state, in Β.4 1105a31-33 order. -/
inductive VirtueCondition where
  /-- `Εἰδώς`. -/
  | knowing
  /-- `ΠροαιρούμενοςΔιΑὐτά`. -/
  | choosingForOwnSake
  /-- `ΒεβαίωςΚαὶἈμετακινήτως`. -/
  | firmAndUnchangeable
  deriving DecidableEq, Fintype

/-- Agent condition source to virtue condition (Β.4 1105a31-33). -/
-- ethica:begin virtueCondition
def virtueCondition : AgentConditionSource → VirtueCondition
  | .knowledge => .knowing
  | .choiceForItsOwnSake => .choosingForOwnSake
  | .firmState => .firmAndUnchangeable
-- ethica:end virtueCondition

/-- Inverse map from virtue condition to agent condition source. -/
def VirtueCondition.source : VirtueCondition → AgentConditionSource
  | .knowing => .knowledge
  | .choosingForOwnSake => .choiceForItsOwnSake
  | .firmAndUnchangeable => .firmState

/-- Whether this condition is counted toward possessing the crafts (Β.4 1105b1-2). -/
-- ethica:begin virtueConditionCountedForCraft
def VirtueCondition.countedForCraft : VirtueCondition → Bool
  | .knowing => true
  | .choosingForOwnSake => false
  | .firmAndUnchangeable => false
-- ethica:end virtueConditionCountedForCraft

/-- Whether this condition arises from repeatedly doing just and temperate acts and counts for
everything in virtue (Β.4 1105b2-5). -/
-- ethica:begin virtueConditionFromRepeatedAction
def VirtueCondition.fromRepeatedAction : VirtueCondition → Bool
  | .knowing => false
  | .choosingForOwnSake => true
  | .firmAndUnchangeable => true
-- ethica:end virtueConditionFromRepeatedAction

/-- Whether an action is performed virtuously: right deed plus all three Β.4 1105a28-33
conditions (`deedRight`, `knowing`, `choosingForOwnSake`, `firm`). -/
-- ethica:begin virtuousActionCheck
def virtuousActionCheck : Bool × Bool × Bool × Bool → Bool
  | (false, false, false, false) => false
  | (false, false, false, true) => false
  | (false, false, true, false) => false
  | (false, false, true, true) => false
  | (false, true, false, false) => false
  | (false, true, false, true) => false
  | (false, true, true, false) => false
  | (false, true, true, true) => false
  | (true, false, false, false) => false
  | (true, false, false, true) => false
  | (true, false, true, false) => false
  | (true, false, true, true) => false
  | (true, true, false, false) => false
  | (true, true, false, true) => false
  | (true, true, true, false) => false
  | (true, true, true, true) => true
-- ethica:end virtuousActionCheck

/-- The three Β.4 1105a31-33 conditions biject with `AgentConditionSource`: knowing alone is
counted for crafts while choice-for-its-own-sake and firmness arise from repeated action, and
acting virtuously requires both a right deed and all three agent conditions (Β.4 1105a28-b9). -/
theorem virtue_condition_division :
    (∀ s, (virtueCondition s).source = s) ∧
      (∀ c, virtueCondition c.source = c) ∧
      Fintype.card VirtueCondition = 3 ∧
      (∀ c : VirtueCondition, c.countedForCraft = true ↔ c = .knowing) ∧
      (∀ c : VirtueCondition, c.fromRepeatedAction = true ↔ c = .choosingForOwnSake ∨ c = .firmAndUnchangeable) ∧
      (∀ d k ch f : Bool, virtuousActionCheck (d, k, ch, f) = true ↔ d = true ∧ k = true ∧ ch = true ∧ f = true) ∧
      virtuousActionCheck (false, true, true, true) = false := by
  decide

/-! ## Becoming good and paternal command vs public law (Κ.9) -/

/-- `ΠαιδείαςΤρόπος`: divine fortune, pre-working the soul, or argument and teaching (Κ.9
1179b20-31). -/
inductive EducationWay where
  /-- `ΘείαΕὐτυχία`. -/
  | divineFortune
  /-- `ΠροδιεργασίαΨυχῆς`. -/
  | soulPreworking
  /-- `ΛόγοςΚαὶΔιδαχή`. -/
  | argumentAndTeaching
  deriving DecidableEq, Fintype

/-- `ἈγαθοῦΓένεσις`: nature, habit, and teaching in Κ.9 1179b20-21 order. -/
inductive GoodnessOrigin where
  /-- `Φύσις`. -/
  | nature
  /-- `Ἔθος`. -/
  | habit
  /-- `Διδαχή`. -/
  | teaching
  deriving DecidableEq, Fintype

/-- Education way to goodness origin (Κ.9 1179b20-31). -/
-- ethica:begin goodnessOrigin
def goodnessOrigin : EducationWay → GoodnessOrigin
  | .divineFortune => .nature
  | .soulPreworking => .habit
  | .argumentAndTeaching => .teaching
-- ethica:end goodnessOrigin

/-- Inverse map from goodness origin to education way. -/
def GoodnessOrigin.way : GoodnessOrigin → EducationWay
  | .nature => .divineFortune
  | .habit => .soulPreworking
  | .teaching => .argumentAndTeaching

/-- Whether this origin is explicitly stated in Κ.9 1179b21-35 to be up to us. -/
-- ethica:begin goodnessOriginUpToUs
def GoodnessOrigin.upToUs : GoodnessOrigin → Option Bool
  | .nature => some false
  | .habit => none
  | .teaching => none
-- ethica:end goodnessOriginUpToUs

/-- Whether this origin pre-works the hearer's soul like soil for seed (Κ.9 1179b24-26). -/
-- ethica:begin goodnessOriginPreworksSoul
def GoodnessOrigin.preworksSoul : GoodnessOrigin → Bool
  | .nature => false
  | .habit => true
  | .teaching => false
-- ethica:end goodnessOriginPreworksSoul

/-- Whether this origin needs prior habituation of the soul in order to prevail (Κ.9 1179b23-26). -/
-- ethica:begin goodnessOriginNeedsHabituation
def GoodnessOrigin.needsPriorHabituation : GoodnessOrigin → Bool
  | .nature => false
  | .habit => false
  | .teaching => true
-- ethica:end goodnessOriginNeedsHabituation

/-- Nature, habit, and teaching biject with `EducationWay`: nature is explicitly stated not to be
up to us, habit uniquely pre-works the soul, and teaching uniquely requires prior habituation (Κ.9
1179b20-35). -/
theorem goodness_origin_division :
    (∀ w, (goodnessOrigin w).way = w) ∧
      (∀ o, goodnessOrigin o.way = o) ∧
      Fintype.card GoodnessOrigin = 3 ∧
      (∀ o : GoodnessOrigin, o.upToUs = some false ↔ o = .nature) ∧
      (∀ o : GoodnessOrigin, o.upToUs = none ↔ o = .habit ∨ o = .teaching) ∧
      (∀ o : GoodnessOrigin, o.preworksSoul = true ↔ o = .habit) ∧
      (∀ o : GoodnessOrigin, o.needsPriorHabituation = true ↔ o = .teaching) := by
  decide

/-- `ΤάξεωςἈρχή`: household paternal command vs public law (Κ.9 1180a18-24, 1180b3-7). -/
inductive CommandSource where
  /-- `ΟἰκιακὴΠατρική`. -/
  | householdPaternal
  /-- `ΚοινὸςΝόμος`. -/
  | publicLaw
  deriving DecidableEq, Fintype

/-- `ΠροστάξεωςΕἶδος`: paternal command vs public law in Κ.9 1180a18-24 order. -/
inductive CommandKind where
  /-- `ΠατρικὴΠρόσταξις`. -/
  | paternalCommand
  /-- `Νόμος`. -/
  | law
  deriving DecidableEq, Fintype

/-- Source to command kind (Κ.9 1180a18-24, 1180b3-7). -/
-- ethica:begin commandKind
def commandKind : CommandSource → CommandKind
  | .householdPaternal => .paternalCommand
  | .publicLaw => .law
-- ethica:end commandKind

/-- Inverse map from command kind to source. -/
def CommandKind.source : CommandKind → CommandSource
  | .paternalCommand => .householdPaternal
  | .law => .publicLaw

/-- Whether the command carries coercive power (Κ.9 1180a18-22). -/
-- ethica:begin commandKindCoercive
def CommandKind.hasCoercivePower : CommandKind → Bool
  | .paternalCommand => false
  | .law => true
-- ethica:end commandKindCoercive

/-- Whether the command operates especially through kinship and benefits in households (Κ.9
1180b3-7). -/
-- ethica:begin commandKindKinshipAndBenefits
def CommandKind.throughKinshipAndBenefits : CommandKind → Bool
  | .paternalCommand => true
  | .law => false
-- ethica:end commandKindKinshipAndBenefits

/-- Paternal command and public law biject with `CommandSource` and are opposed on coercive power
versus household kinship and benefits (Κ.9 1180a18-24, 1180b3-7). -/
theorem command_kind_division :
    (∀ s, (commandKind s).source = s) ∧
      (∀ k, commandKind k.source = k) ∧
      Fintype.card CommandKind = 2 ∧
      (∀ k : CommandKind, k.hasCoercivePower = true ↔ k = .law) ∧
      (∀ k : CommandKind, k.throughKinshipAndBenefits = true ↔ k = .paternalCommand) := by
  decide

/-! ### Cleverness vs practical wisdom and natural vs proper virtue (Ζ.12-13) -/

/-- Differentiae of the two opinative kinds (`ΔοξαστικοῦὍρος`, Ζ.12 1144a23-b1,
Ζ.13 1144b14-15). -/
inductive OpinativeCriterion where
  /-- `ΔύναμιςΠρὸςΣκοπόν`. -/
  | capacityForMark
  /-- `ἝξιςΜετὰΔεινότητοςΚαὶἈρετῆς`. -/
  | stateWithClevernessAndVirtue
  deriving DecidableEq, Fintype

/-- Cleverness and practical wisdom on the opinative side (`ΔοξαστικοῦΕἶδος`,
Ζ.13 1144b14-15). -/
inductive OpinativeKind where
  /-- `Δεινότης`. -/
  | cleverness
  /-- `Φρόνησις`. -/
  | practicalWisdom
  deriving DecidableEq, Fintype

/-- Criterion to opinative kind (Ζ.12 1144a23-b1, Ζ.13 1144b14-15). -/
-- ethica:begin opinativeKind
def opinativeKind : OpinativeCriterion → OpinativeKind
  | .capacityForMark => .cleverness
  | .stateWithClevernessAndVirtue => .practicalWisdom
-- ethica:end opinativeKind

/-- Inverse map from opinative kind to criterion. -/
def OpinativeKind.criterion : OpinativeKind → OpinativeCriterion
  | .cleverness => .capacityForMark
  | .practicalWisdom => .stateWithClevernessAndVirtue

/-- Whether the opinative kind is a state rather than merely a capacity (Ζ.12
1144a23-30). -/
-- ethica:begin opinativeIsState
def OpinativeKind.isState : OpinativeKind → Bool
  | .cleverness => false
  | .practicalWisdom => true
-- ethica:end opinativeIsState

/-- Whether the opinative kind can exist without ethical virtue (Ζ.12
1144a26-b1). -/
-- ethica:begin opinativeWithoutVirtue
def OpinativeKind.withoutVirtue : OpinativeKind → Bool
  | .cleverness => true
  | .practicalWisdom => false
-- ethica:end opinativeWithoutVirtue

/-- Corresponding intellectual state when it is a state (Ζ.12 1144a28-30). -/
-- ethica:begin opinativeIntellectualState
def OpinativeKind.intellectualState : OpinativeKind → Option IntellectualState
  | .cleverness => none
  | .practicalWisdom => some .practicalWisdom
-- ethica:end opinativeIntellectualState

/-- Cleverness and practical wisdom biject with `OpinativeCriterion`; practical
wisdom alone is a state, cannot exist without ethical virtue, and corresponds to
the unique virtue of the calculative part (Ζ.12 1144a23-b1, Ζ.13 1144b14-15). -/
theorem opinative_kind_division :
    (∀ c, (opinativeKind c).criterion = c) ∧
      (∀ k, opinativeKind k.criterion = k) ∧
      Fintype.card OpinativeKind = 2 ∧
      (∀ k : OpinativeKind, k.isState = true ↔ k = .practicalWisdom) ∧
      (∀ k : OpinativeKind, k.withoutVirtue = true ↔ k = .cleverness) ∧
      (∀ k : OpinativeKind,
        k.intellectualState = some .practicalWisdom ↔ k.isState = true) ∧
      (∀ (k : OpinativeKind) (s : IntellectualState),
        k.intellectualState = some s → s.virtueOfPart = some RationalPart.calculative) := by
  decide

/-- Differentiae of natural and proper ethical virtue (`ἈρετῆςΚυριότης`, Ζ.13
1144b4-28). -/
inductive VirtueAuthoritativeness where
  /-- `ἘκΓενετῆςἌνευΦρονήσεως`. -/
  | fromBirthWithoutPracticalWisdom
  /-- `ΜετὰΦρονήσεως`. -/
  | withPracticalWisdom
  deriving DecidableEq, Fintype

/-- Natural virtue and proper virtue on the character side (`ἨθικῆςἈρετῆςΕἶδος`,
Ζ.13 1144b15-16). -/
inductive EthicalVirtueKind where
  /-- `Φυσική`. -/
  | natural
  /-- `Κυρία`. -/
  | proper
  deriving DecidableEq, Fintype

/-- Authoritativeness to ethical virtue kind (Ζ.13 1144b1-1145a2). -/
-- ethica:begin ethicalVirtueKind
def ethicalVirtueKind : VirtueAuthoritativeness → EthicalVirtueKind
  | .fromBirthWithoutPracticalWisdom => .natural
  | .withPracticalWisdom => .proper
-- ethica:end ethicalVirtueKind

/-- Inverse map from ethical virtue kind to authoritativeness. -/
def EthicalVirtueKind.authoritativeness : EthicalVirtueKind → VirtueAuthoritativeness
  | .natural => .fromBirthWithoutPracticalWisdom
  | .proper => .withPracticalWisdom

/-- Whether this kind of ethical virtue belongs also to children and beasts
(Ζ.13 1144b8-9). -/
-- ethica:begin ethicalVirtueInChildrenAndBeasts
def EthicalVirtueKind.inChildrenAndBeasts : EthicalVirtueKind → Bool
  | .natural => true
  | .proper => false
-- ethica:end ethicalVirtueInChildrenAndBeasts

/-- Whether this kind of ethical virtue is accompanied by practical wisdom
(Ζ.13 1144b16-17, 1144b26-28). -/
-- ethica:begin ethicalVirtueWithPracticalWisdom
def EthicalVirtueKind.withPracticalWisdom : EthicalVirtueKind → Bool
  | .natural => false
  | .proper => true
-- ethica:end ethicalVirtueWithPracticalWisdom

/-- Whether the virtues of this kind can be separated from one another (Ζ.13
1144b32-1145a2). -/
-- ethica:begin ethicalVirtueSeparable
def EthicalVirtueKind.separable : EthicalVirtueKind → Bool
  | .natural => true
  | .proper => false
-- ethica:end ethicalVirtueSeparable

/-- Opinative analogue: as cleverness to practical wisdom, so natural to proper
virtue (Ζ.13 1144b1-4, 1144b14-17). -/
-- ethica:begin ethicalVirtueAnalogue
def EthicalVirtueKind.opinativeAnalogue : EthicalVirtueKind → OpinativeKind
  | .natural => .cleverness
  | .proper => .practicalWisdom
-- ethica:end ethicalVirtueAnalogue

/-- Natural and proper ethical virtue biject with `VirtueAuthoritativeness` and
align bijectively with `OpinativeKind`: proper virtue alone is inseparable and
accompanied by practical wisdom, matching the opinative state that cannot exist
without virtue (Ζ.13 1144b1-1145a2). -/
theorem ethical_virtue_kind_division :
    (∀ a, (ethicalVirtueKind a).authoritativeness = a) ∧
      (∀ v, ethicalVirtueKind v.authoritativeness = v) ∧
      Fintype.card EthicalVirtueKind = 2 ∧
      (∀ v : EthicalVirtueKind, v.inChildrenAndBeasts = true ↔ v = .natural) ∧
      (∀ v : EthicalVirtueKind, v.withPracticalWisdom = true ↔ v = .proper) ∧
      (∀ v : EthicalVirtueKind, v.separable = true ↔ v = .natural) ∧
      (∀ v : EthicalVirtueKind,
        v.withPracticalWisdom = v.opinativeAnalogue.isState ∧
        v.separable = v.opinativeAnalogue.withoutVirtue) ∧
      (∀ o : OpinativeKind, ∃ v : EthicalVirtueKind, v.opinativeAnalogue = o) := by
  decide

/-! ### General vs particular justice and political vs household-likeness justice (Ε.1-2, Ε.6) -/

/-- Criterion dividing general and particular justice (`ΔικαίουΜέτρον`, Ε.1
1129a31-b1, Ε.2 1130b8-16). -/
inductive JusticeCriterion where
  /-- `Νόμιμον`. -/
  | lawful
  /-- `Ἴσον`. -/
  | equal
  deriving DecidableEq, Fintype

/-- General (whole) and particular justice (`ΔικαιοσύνηςΤάξις`, Ε.1-2). -/
inductive JusticeScope where
  /-- `Ὅλη`. -/
  | whole
  /-- `ΚατὰΜέρος`. -/
  | particular
  deriving DecidableEq, Fintype

/-- Criterion to justice scope (Ε.1 1129a31-1130a13, Ε.2 1130a14-b29). -/
-- ethica:begin justiceScope
def justiceScope : JusticeCriterion → JusticeScope
  | .lawful => .whole
  | .equal => .particular
-- ethica:end justiceScope

/-- Inverse map from justice scope to criterion. -/
def JusticeScope.criterion : JusticeScope → JusticeCriterion
  | .whole => .lawful
  | .particular => .equal

/-- Whether the justice exercises its power toward another (Ε.2 1130b1). -/
-- ethica:begin justiceScopeOtherDirected
def JusticeScope.otherDirected : JusticeScope → Bool
  | .whole => true
  | .particular => true
-- ethica:end justiceScopeOtherDirected

/-- Whether the justice is whole virtue rather than a part (Ε.1 1130a8-9). -/
-- ethica:begin justiceScopeWholeVirtue
def JusticeScope.isWholeVirtue : JusticeScope → Bool
  | .whole => true
  | .particular => false
-- ethica:end justiceScopeWholeVirtue

/-- Whether the justice is a part of whole justice (Ε.2 1130b10-16). -/
-- ethica:begin justiceScopePartOfWhole
def JusticeScope.isPartOfWhole : JusticeScope → Bool
  | .whole => false
  | .particular => true
-- ethica:end justiceScopePartOfWhole

/-- Whether the contrary injustice is defined by pleonexia and gain (Ε.2
1130a16-b5). -/
-- ethica:begin justiceScopeContraryPleonexia
def JusticeScope.contraryByPleonexia : JusticeScope → Bool
  | .whole => false
  | .particular => true
-- ethica:end justiceScopeContraryPleonexia

/-- General and particular justice biject with `JusticeCriterion`: both are
other-directed, while whole virtue and part-of-whole/pleonexia cleanly oppose
the two scopes (Ε.1 1129a31-1130a13, Ε.2 1130a14-b29). -/
theorem justice_scope_division :
    (∀ c, (justiceScope c).criterion = c) ∧
      (∀ s, justiceScope s.criterion = s) ∧
      Fintype.card JusticeScope = 2 ∧
      (∀ s : JusticeScope, s.otherDirected = true) ∧
      (∀ s : JusticeScope, s.isWholeVirtue = true ↔ s = .whole) ∧
      (∀ s : JusticeScope, s.isPartOfWhole = true ↔ s = .particular) ∧
      (∀ s : JusticeScope, s.contraryByPleonexia = true ↔ s = .particular) := by
  decide

/-- Three household relations admitting justice by likeness (`ΟἰκίαςΣχέσις`, Ε.6
1134b8-18). -/
inductive HouseholdJusticeRelation where
  /-- `ΠρὸςΚτῆμα`. -/
  | towardProperty
  /-- `ΠρὸςΤέκνονἈχώριστον`. -/
  | towardUnseparatedChild
  /-- `ΠρὸςΓυναῖκα`. -/
  | towardWife
  deriving DecidableEq, Fintype

/-- Community kind determining unqualified political vs likeness justice
(`ΚοινωνίαςΤύπος`, Ε.6 1134a24-b18). -/
inductive JusticeCommunity where
  /-- `ἘλεύθεροιΚαὶἼσοι`. -/
  | freeAndEqual
  /-- `ΚαθὉμοιότητα`. -/
  | byLikeness (rel : HouseholdJusticeRelation)
  deriving DecidableEq, Fintype

/-- Political justice and the three household-likeness justices
(`ΚοινωνίαςΔίκαιον`, Ε.6 1134a24-b18). -/
inductive CommunityJustice where
  /-- `Πολιτικόν`. -/
  | political
  /-- `Δεσποτικόν`. -/
  | despotic
  /-- `Πατρικόν`. -/
  | paternal
  /-- `Οἰκονομικόν`. -/
  | household
  deriving DecidableEq, Fintype

/-- Community kind to justice form (Ε.6 1134a24-b18). -/
-- ethica:begin communityJustice
def communityJustice : JusticeCommunity → CommunityJustice
  | .freeAndEqual => .political
  | .byLikeness .towardProperty => .despotic
  | .byLikeness .towardUnseparatedChild => .paternal
  | .byLikeness .towardWife => .household
-- ethica:end communityJustice

/-- Inverse map from community justice form to community kind. -/
def CommunityJustice.community : CommunityJustice → JusticeCommunity
  | .political => .freeAndEqual
  | .despotic => .byLikeness .towardProperty
  | .paternal => .byLikeness .towardUnseparatedChild
  | .household => .byLikeness .towardWife

/-- Whether this is unqualified political justice under law (Ε.6 1134a25-32,
1134b13-18). -/
-- ethica:begin communityJusticePolitical
def CommunityJustice.isUnqualifiedPolitical : CommunityJustice → Bool
  | .political => true
  | .despotic => false
  | .paternal => false
  | .household => false
-- ethica:end communityJusticePolitical

/-- Whether this is justice only by likeness (Ε.6 1134a28-30, 1134b8-18). -/
-- ethica:begin communityJusticeByLikeness
def CommunityJustice.byLikeness : CommunityJustice → Bool
  | .political => false
  | .despotic => true
  | .paternal => true
  | .household => true
-- ethica:end communityJusticeByLikeness

/-- Whether the object is treated as part of oneself so that no unqualified
injustice holds toward it (Ε.6 1134b9-12). -/
-- ethica:begin communityJusticeAsPartOfSelf
def CommunityJustice.asPartOfSelf : CommunityJustice → Bool
  | .political => false
  | .despotic => true
  | .paternal => true
  | .household => false
-- ethica:end communityJusticeAsPartOfSelf

/-- Strict partial order of more-just forms in Ε.6 (`Πολιτικόν > Οἰκονομικόν >
Δεσποτικόν, Πατρικόν`, leaving despotic vs paternal incomparable). -/
-- ethica:begin communityJusticeMoreJust
def CommunityJustice.moreJust : CommunityJustice × CommunityJustice → Bool
  | (.political, .political) => false
  | (.political, .despotic) => true
  | (.political, .paternal) => true
  | (.political, .household) => true
  | (.despotic, .political) => false
  | (.despotic, .despotic) => false
  | (.despotic, .paternal) => false
  | (.despotic, .household) => false
  | (.paternal, .political) => false
  | (.paternal, .despotic) => false
  | (.paternal, .paternal) => false
  | (.paternal, .household) => false
  | (.household, .political) => false
  | (.household, .despotic) => true
  | (.household, .paternal) => true
  | (.household, .household) => false
-- ethica:end communityJusticeMoreJust

/-- Political and household-likeness justices biject with `JusticeCommunity`,
and `moreJust` is a strict partial order with political above every likeness
form, household above despotic and paternal, and despotic vs paternal left open
(Ε.6 1134a24-b18). -/
theorem community_justice_division :
    (∀ c, (communityJustice c).community = c) ∧
      (∀ j, communityJustice j.community = j) ∧
      Fintype.card CommunityJustice = 4 ∧
      (∀ j : CommunityJustice, j.isUnqualifiedPolitical = true ↔ j = .political) ∧
      (∀ j : CommunityJustice, j.byLikeness = !j.isUnqualifiedPolitical) ∧
      (∀ j : CommunityJustice, j.asPartOfSelf = true ↔ (j = .despotic ∨ j = .paternal)) ∧
      (∀ a : CommunityJustice, CommunityJustice.moreJust (a, a) = false) ∧
      (∀ a b : CommunityJustice,
        CommunityJustice.moreJust (a, b) = true → CommunityJustice.moreJust (b, a) = false) ∧
      (∀ a b c : CommunityJustice,
        CommunityJustice.moreJust (a, b) = true →
        CommunityJustice.moreJust (b, c) = true →
        CommunityJustice.moreJust (a, c) = true) ∧
      (∀ j : CommunityJustice,
        CommunityJustice.moreJust (.political, j) = true ↔ j.byLikeness = true) ∧
      (∀ j : CommunityJustice,
        CommunityJustice.moreJust (.household, j) = true ↔ j.asPartOfSelf = true) ∧
      (∀ a b : CommunityJustice,
        a.asPartOfSelf = true → CommunityJustice.moreJust (a, b) = false) ∧
      CommunityJustice.moreJust (.despotic, .paternal) = false ∧
      CommunityJustice.moreJust (.paternal, .despotic) = false := by
  decide

/-! ### Proper vs alien pleasures, pleasure quality, and honour ranks (Κ.5, Α.12) -/

/-- Source of a pleasure relative to a given activity (`ἩδονῆςΠηγή`, Κ.5
1175a28-b24). -/
inductive PleasureSource where
  /-- `ἘπὶΤῇἘνεργείᾳΚαθΑὑτήν`. -/
  | fromActivityItself
  /-- `ἈφἙτέραςἘνεργείας`. -/
  | fromAnotherActivity
  deriving DecidableEq, Fintype

/-- Proper vs alien pleasure (`ἩδονῆςΣχέσις`, Κ.5 1175a28-b24). -/
inductive PleasureRelation where
  /-- `Οἰκεία`. -/
  | proper
  /-- `Ἀλλοτρία`. -/
  | alien
  deriving DecidableEq, Fintype

/-- Source to pleasure relation (Κ.5 1175a28-b24). -/
-- ethica:begin pleasureRelation
def pleasureRelation : PleasureSource → PleasureRelation
  | .fromActivityItself => .proper
  | .fromAnotherActivity => .alien
-- ethica:end pleasureRelation

/-- Inverse map from pleasure relation to source. -/
def PleasureRelation.source : PleasureRelation → PleasureSource
  | .proper => .fromActivityItself
  | .alien => .fromAnotherActivity

/-- Whether the pleasure intensifies and sharpens the activity (Κ.5
1175a30-b1, 1175b13-15). -/
-- ethica:begin pleasureRelationIntensifies
def PleasureRelation.intensifiesActivity : PleasureRelation → Bool
  | .proper => true
  | .alien => false
-- ethica:end pleasureRelationIntensifies

/-- Whether the pleasure impedes and harms the activity (Κ.5 1175b1-24). -/
-- ethica:begin pleasureRelationImpedes
def PleasureRelation.impedesActivity : PleasureRelation → Bool
  | .proper => false
  | .alien => true
-- ethica:end pleasureRelationImpedes

/-- Whether the pleasure acts much like a proper pain toward the activity
(Κ.5 1175b16-24). -/
-- ethica:begin pleasureRelationLikeProperPain
def PleasureRelation.likeProperPain : PleasureRelation → Bool
  | .proper => false
  | .alien => true
-- ethica:end pleasureRelationLikeProperPain

/-- Proper and alien pleasure biject with `PleasureSource` and are opposed on
intensifying versus impeding the activity like a proper pain (Κ.5 1175a28-b24). -/
theorem pleasure_relation_division :
    (∀ s, (pleasureRelation s).source = s) ∧
      (∀ r, pleasureRelation r.source = r) ∧
      Fintype.card PleasureRelation = 2 ∧
      (∀ r : PleasureRelation, r.intensifiesActivity = true ↔ r = .proper) ∧
      (∀ r : PleasureRelation, r.impedesActivity = true ↔ r = .alien) ∧
      (∀ r : PleasureRelation, r.likeProperPain = true ↔ r = .alien) := by
  decide

/-- Ethical quality of an activity (`ἘνεργείαςΠοιότης`, Κ.5 1175b24-28). -/
inductive ActivityQuality where
  /-- `Σπουδαία`. -/
  | worthy
  /-- `Φαύλη`. -/
  | base
  /-- `Οὐδετέρα`. -/
  | neutral
  deriving DecidableEq, Fintype

/-- Ethical quality of a proper pleasure (`ἩδονῆςΠοιότης`, Κ.5 1175b24-28). -/
inductive PleasureQuality where
  /-- `Ἐπιεικής`. -/
  | decent
  /-- `Μοχθηρά`. -/
  | bad
  /-- `Οὐδετέρα`. -/
  | neutral
  deriving DecidableEq, Fintype

/-- Activity quality to proper pleasure quality (Κ.5 1175b24-28). -/
-- ethica:begin pleasureQuality
def pleasureQuality : ActivityQuality → PleasureQuality
  | .worthy => .decent
  | .base => .bad
  | .neutral => .neutral
-- ethica:end pleasureQuality

/-- Inverse map from pleasure quality to activity quality. -/
def PleasureQuality.activityQuality : PleasureQuality → ActivityQuality
  | .decent => .worthy
  | .bad => .base
  | .neutral => .neutral

/-- Whether the proper pleasure is choiceworthy (Κ.5 1175b25-27). -/
-- ethica:begin pleasureQualityChoiceworthy
def PleasureQuality.choiceworthy : PleasureQuality → Bool
  | .decent => true
  | .bad => false
  | .neutral => false
-- ethica:end pleasureQualityChoiceworthy

/-- Whether the proper pleasure is avoidable (Κ.5 1175b25-28). -/
-- ethica:begin pleasureQualityAvoidable
def PleasureQuality.avoidable : PleasureQuality → Bool
  | .decent => false
  | .bad => true
  | .neutral => false
-- ethica:end pleasureQualityAvoidable

/-- Whether the proper pleasure is neither choiceworthy nor avoidable
(Κ.5 1175b25-26). -/
-- ethica:begin pleasureQualityNeutral
def PleasureQuality.isNeutral : PleasureQuality → Bool
  | .decent => false
  | .bad => false
  | .neutral => true
-- ethica:end pleasureQualityNeutral

/-- Proper pleasure quality bijects with `ActivityQuality` and partitions into
choiceworthy, avoidable, and neutral (Κ.5 1175b24-28). -/
theorem pleasure_quality_division :
    (∀ a, (pleasureQuality a).activityQuality = a) ∧
      (∀ q, pleasureQuality q.activityQuality = q) ∧
      Fintype.card PleasureQuality = 3 ∧
      (∀ q : PleasureQuality, q.choiceworthy = true ↔ q = .decent) ∧
      (∀ q : PleasureQuality, q.avoidable = true ↔ q = .bad) ∧
      (∀ q : PleasureQuality, q.isNeutral = true ↔ q = .neutral) := by
  decide

/-- Ground of praise, prize, or bare capacity (`ΤιμῆςΛόγος`, Α.12
1101b10-1102a4). -/
inductive HonourGround where
  /-- `ΔιἈναφορᾶς`. -/
  | byReference
  /-- `ἈρχὴΚαὶΤέλειον`. -/
  | principleAndComplete
  /-- `ΨιλὴΔύναμις`. -/
  | bareCapacity
  deriving DecidableEq, Fintype

/-- Praiseworthy, prized, and capacities (`ἈγαθοῦΤιμή`, Α.12 1101b10-12). -/
inductive HonourRank where
  /-- `Ἐπαινετόν`. -/
  | praiseworthy
  /-- `Τίμιον`. -/
  | prized
  /-- `Δύναμις`. -/
  | capacity
  deriving DecidableEq, Fintype

/-- Ground to honour rank (Α.12 1101b10-1102a4). -/
-- ethica:begin honourRank
def honourRank : HonourGround → HonourRank
  | .byReference => .praiseworthy
  | .principleAndComplete => .prized
  | .bareCapacity => .capacity
-- ethica:end honourRank

/-- Inverse map from honour rank to ground. -/
def HonourRank.ground : HonourRank → HonourGround
  | .praiseworthy => .byReference
  | .prized => .principleAndComplete
  | .capacity => .bareCapacity

/-- Whether praised by reference (Α.12 1101b12-22, Β.5 1106a6-10). -/
-- ethica:begin honourRankPraised
def HonourRank.isPraised : HonourRank → Bool
  | .praiseworthy => true
  | .prized => false
  | .capacity => false
-- ethica:end honourRankPraised

/-- Whether called blessed as something more divine and better (Α.12
1101b23-27). -/
-- ethica:begin honourRankBlessed
def HonourRank.isBlessed : HonourRank → Bool
  | .praiseworthy => false
  | .prized => true
  | .capacity => false
-- ethica:end honourRankBlessed

/-- Whether happiness belongs to this rank (Α.12 1101b10-12, 1102a1-2). -/
-- ethica:begin honourRankHappiness
def HonourRank.isHappinessRank : HonourRank → Bool
  | .praiseworthy => false
  | .prized => true
  | .capacity => false
-- ethica:end honourRankHappiness

/-- Whether superior to what is praised (Α.12 1101b21-22, 1101b29-30). -/
-- ethica:begin honourRankAbovePraise
def HonourRank.abovePraise : HonourRank → Bool
  | .praiseworthy => false
  | .prized => true
  | .capacity => false
-- ethica:end honourRankAbovePraise

/-- Praiseworthy goods, prized principles, and capacities biject with
`HonourGround`: prized goods alone are blessed, stand above praise, and hold
happiness, while capacities are neither praised nor blessed (Α.12
1101b10-1102a4). -/
theorem honour_rank_division :
    (∀ g, (honourRank g).ground = g) ∧
      (∀ r, honourRank r.ground = r) ∧
      Fintype.card HonourRank = 3 ∧
      (∀ r : HonourRank, r.isPraised = true ↔ r = .praiseworthy) ∧
      (∀ r : HonourRank, r.isBlessed = true ↔ r = .prized) ∧
      (∀ r : HonourRank, r.isHappinessRank = true ↔ r = .prized) ∧
      (∀ r : HonourRank, r.abovePraise = true ↔ r = .prized) ∧
      (∀ r : HonourRank, ¬(r.isPraised = true ∧ r.isBlessed = true)) := by
  decide

/-! ### Temperance, the five senses, and common vs peculiar appetites (Γ.10-11) -/

/-- Whether the body is affected in the pleasure (`ἩδονῆςΠάθος`, Γ.10
1117b28-1118a2). -/
inductive PleasureAffection where
  /-- `ΟὐΣωματική`. -/
  | nonBodily
  /-- `Σωματική`. -/
  | bodily
  deriving DecidableEq, Fintype

/-- Soul vs bodily pleasures (`ἩδονῆςΧώρα`, Γ.10 1117b28-1118a2). -/
inductive PleasureSeat where
  /-- `Ψυχική`. -/
  | ofSoul
  /-- `Σωματική`. -/
  | bodily
  deriving DecidableEq, Fintype

/-- Affection to pleasure seat (Γ.10 1117b28-1118a2). -/
-- ethica:begin pleasureSeat
def pleasureSeat : PleasureAffection → PleasureSeat
  | .nonBodily => .ofSoul
  | .bodily => .bodily
-- ethica:end pleasureSeat

/-- Inverse map from pleasure seat to affection. -/
def PleasureSeat.affection : PleasureSeat → PleasureAffection
  | .ofSoul => .nonBodily
  | .bodily => .bodily

/-- Whether temperance and intemperance can occur within this class of
pleasures (Γ.10 1117b31-1118a2). -/
-- ethica:begin pleasureSeatAdmitsTemperance
def PleasureSeat.admitsTemperance : PleasureSeat → Bool
  | .ofSoul => false
  | .bodily => true
-- ethica:end pleasureSeatAdmitsTemperance

/-- Soul and bodily pleasures biject with `PleasureAffection`; only bodily
pleasures admit temperance and intemperance (Γ.10 1117b28-1118a2). -/
theorem pleasure_seat_division :
    (∀ a, (pleasureSeat a).affection = a) ∧
      (∀ s, pleasureSeat s.affection = s) ∧
      Fintype.card PleasureSeat = 2 ∧
      (∀ s : PleasureSeat, s.admitsTemperance = true ↔ s = .bodily) := by
  decide

/-- Three senses outside proper temperance and intemperance
(`ἌνευἈκολασίαςΑἴσθησις`, Γ.10 1118a2-23). -/
inductive NonIntemperanceSense where
  /-- `ΧρώματαΚαὶΣχήματα`. -/
  | coloursAndShapes
  /-- `ΜέληΚαὶὙπόκρισις`. -/
  | melodiesAndActing
  /-- `ὈσμαὶΚαθΑὑτάς`. -/
  | odoursPerSe
  deriving DecidableEq, Fintype

/-- Two senses shared per se with other animals (`ΖῴοιςΚοινὴΑἴσθησις`, Γ.10
1118a23-b8). -/
inductive AnimalSharedSense where
  /-- `Ἀπόλαυσις`. -/
  | enjoyment
  /-- `ΚρίσιςΧυμῶν`. -/
  | flavourDiscrimination
  deriving DecidableEq, Fintype

/-- Relation of the five senses to temperance (`ΑἰσθήσεωςΠεδίον`, Γ.10
1118a2-b8). -/
inductive SenseSphere where
  /-- `ΟὐΚυρίωςΣωφροσύνης`. -/
  | notProperlyTemperance (s : NonIntemperanceSense)
  /-- `ΣωφροσύνηςΚαὶἈκολασίας`. -/
  | temperanceAndIntemperance (s : AnimalSharedSense)
  deriving DecidableEq, Fintype

/-- The five bodily senses in Γ.10 1118a2-26 order (`ΑἰσθήσεωςἩδονή`). -/
inductive SensePleasure where
  /-- `Ὄψις`. -/
  | sight
  /-- `Ἀκοή`. -/
  | hearing
  /-- `Ὄσφρησις`. -/
  | smell
  /-- `Ἁφή`. -/
  | touch
  /-- `Γεῦσις`. -/
  | taste
  deriving DecidableEq, Fintype

/-- Sphere to sense pleasure (Γ.10 1118a2-b8). -/
-- ethica:begin sensePleasure
def sensePleasure : SenseSphere → SensePleasure
  | .notProperlyTemperance .coloursAndShapes => .sight
  | .notProperlyTemperance .melodiesAndActing => .hearing
  | .notProperlyTemperance .odoursPerSe => .smell
  | .temperanceAndIntemperance .enjoyment => .touch
  | .temperanceAndIntemperance .flavourDiscrimination => .taste
-- ethica:end sensePleasure

/-- Inverse map from sense pleasure to sphere. -/
def SensePleasure.sphere : SensePleasure → SenseSphere
  | .sight => .notProperlyTemperance .coloursAndShapes
  | .hearing => .notProperlyTemperance .melodiesAndActing
  | .smell => .notProperlyTemperance .odoursPerSe
  | .touch => .temperanceAndIntemperance .enjoyment
  | .taste => .temperanceAndIntemperance .flavourDiscrimination

/-- Whether temperance and intemperance properly concern this sense (Γ.10
1118a23-26). -/
-- ethica:begin sensePleasureTemperanceSphere
def SensePleasure.inTemperanceSphere : SensePleasure → Bool
  | .sight => false
  | .hearing => false
  | .smell => false
  | .touch => true
  | .taste => true
-- ethica:end sensePleasureTemperanceSphere

/-- Whether other animals share per se in this sense's pleasures (Γ.10
1118a16-26). -/
-- ethica:begin sensePleasureSharedWithAnimals
def SensePleasure.sharedPerSeWithAnimals : SensePleasure → Bool
  | .sight => false
  | .hearing => false
  | .smell => false
  | .touch => true
  | .taste => true
-- ethica:end sensePleasureSharedWithAnimals

/-- Whether this is the most widely shared sense through which intemperate
enjoyment takes place (Γ.10 1118a30-b2). -/
-- ethica:begin sensePleasurePrimaryIntemperance
def SensePleasure.primaryIntemperance : SensePleasure → Bool
  | .sight => false
  | .hearing => false
  | .smell => false
  | .touch => true
  | .taste => false
-- ethica:end sensePleasurePrimaryIntemperance

/-- The five bodily senses biject with `SenseSphere`: touch and taste are
precisely the senses shared per se with other animals and the sphere of
temperance/intemperance, and touch alone is primary for intemperance (Γ.10
1118a2-b8). -/
theorem sense_pleasure_division :
    (∀ p, (sensePleasure p).sphere = p) ∧
      (∀ s, sensePleasure s.sphere = s) ∧
      Fintype.card SensePleasure = 5 ∧
      (∀ s : SensePleasure, s.inTemperanceSphere = true ↔ (s = .touch ∨ s = .taste)) ∧
      (∀ s : SensePleasure, s.sharedPerSeWithAnimals = s.inTemperanceSphere) ∧
      (∀ s : SensePleasure, s.primaryIntemperance = true ↔ s = .touch) := by
  decide

/-- Nature of common vs peculiar appetites (`ἘπιθυμίαςΦύσις`, Γ.11 1118b8-19). -/
inductive AppetiteNature where
  /-- `ΚοινὴἈναπλήρωσις`. -/
  | commonReplenishment
  /-- `ΤοιᾶσδεΚαὶἘπίθετος`. -/
  | particularAcquired
  deriving DecidableEq, Fintype

/-- Common/natural vs peculiar/acquired appetites (`ἘπιθυμίαςΕἶδος`, Γ.11
1118b8-27). -/
inductive AppetiteKind where
  /-- `ΚοινὴΚαὶΦυσική`. -/
  | commonAndNatural
  /-- `ἼδιοςΚαὶἘπίθετος`. -/
  | peculiarAndAcquired
  deriving DecidableEq, Fintype

/-- Nature to appetite kind (Γ.11 1118b8-27). -/
-- ethica:begin appetiteKind
def appetiteKind : AppetiteNature → AppetiteKind
  | .commonReplenishment => .commonAndNatural
  | .particularAcquired => .peculiarAndAcquired
-- ethica:end appetiteKind

/-- Inverse map from appetite kind to nature. -/
def AppetiteKind.nature : AppetiteKind → AppetiteNature
  | .commonAndNatural => .commonReplenishment
  | .peculiarAndAcquired => .particularAcquired

/-- Whether common to everyone in need (Γ.11 1118b8-13). -/
-- ethica:begin appetiteKindCommon
def AppetiteKind.commonToAll : AppetiteKind → Bool
  | .commonAndNatural => true
  | .peculiarAndAcquired => false
-- ethica:end appetiteKindCommon

/-- Whether few err and in one direction only, toward excess (Γ.11 1118b15-16). -/
-- ethica:begin appetiteKindErrInOneWay
def AppetiteKind.errInOneDirectionOnly : AppetiteKind → Bool
  | .commonAndNatural => true
  | .peculiarAndAcquired => false
-- ethica:end appetiteKindErrInOneWay

/-- Whether many err and in many ways (Γ.11 1118b21-27). -/
-- ethica:begin appetiteKindManyErrManyWays
def AppetiteKind.manyErrInManyWays : AppetiteKind → Bool
  | .commonAndNatural => false
  | .peculiarAndAcquired => true
-- ethica:end appetiteKindManyErrManyWays

/-- Common/natural and peculiar/acquired appetites biject with
`AppetiteNature` and are opposed on commonality and error modes (Γ.11
1118b8-27). -/
theorem appetite_kind_division :
    (∀ n, (appetiteKind n).nature = n) ∧
      (∀ k, appetiteKind k.nature = k) ∧
      Fintype.card AppetiteKind = 2 ∧
      (∀ k : AppetiteKind, k.commonToAll = true ↔ k = .commonAndNatural) ∧
      (∀ k : AppetiteKind, k.errInOneDirectionOnly = true ↔ k = .commonAndNatural) ∧
      (∀ k : AppetiteKind, k.manyErrInManyWays = true ↔ k = .peculiarAndAcquired) := by
  decide

/-! ## Liberality, wealth vices, parts of illiberality, and shame (Δ.1, Δ.9) -/

/-- `ΧρημάτωνΣχέσις`: use vs possession of wealth (Δ.1 1120a8-9). -/
inductive WealthRelation where
  /-- `Χρῆσις`. -/
  | use
  /-- `Κτῆσις`. -/
  | possession
  deriving DecidableEq, Fintype

/-- `ΧρημάτωνΠρᾶξις`: giving/spending vs taking/keeping wealth, in Δ.1 1119b25-1120a23 order. -/
inductive WealthAction where
  /-- `Δόσις`. -/
  | giving
  /-- `Λῆψις`. -/
  | taking
  deriving DecidableEq, Fintype

/-- Wealth relation to action (Δ.1 1120a8-9). -/
-- ethica:begin wealthAction
def wealthAction : WealthRelation → WealthAction
  | .use => .giving
  | .possession => .taking
-- ethica:end wealthAction

/-- Inverse map from wealth action to relation. -/
def WealthAction.relation : WealthAction → WealthRelation
  | .giving => .use
  | .taking => .possession

/-- Whether the action is use of wealth rather than possession (Δ.1 1120a8-9). -/
-- ethica:begin wealthActionIsUse
def WealthAction.isUse : WealthAction → Bool
  | .giving => true
  | .taking => false
-- ethica:end wealthActionIsUse

/-- Whether liberality lies more in this action (Δ.1 1119b25-26, 1120a9-11). -/
-- ethica:begin wealthActionMoreOfLiberality
def WealthAction.moreOfLiberality : WealthAction → Bool
  | .giving => true
  | .taking => false
-- ethica:end wealthActionMoreOfLiberality

/-- Whether doing well and noble deeds follow this action (Δ.1 1120a13-15). -/
-- ethica:begin wealthActionFollowsDoingWell
def WealthAction.followsDoingWell : WealthAction → Bool
  | .giving => true
  | .taking => false
-- ethica:end wealthActionFollowsDoingWell

/-- Giving and taking biject with `WealthRelation`, and giving is uniquely use of wealth, primary
for liberality, and tied to doing well (Δ.1 1119b25-1120a23). -/
theorem wealth_action_division :
    (∀ r, (wealthAction r).relation = r) ∧
      (∀ a, wealthAction a.relation = a) ∧
      Fintype.card WealthAction = 2 ∧
      (∀ a : WealthAction, a.isUse = true ↔ a = .giving) ∧
      (∀ a : WealthAction, a.moreOfLiberality = true ↔ a = .giving) ∧
      (∀ a : WealthAction, a.followsDoingWell = true ↔ a = .giving) := by
  decide

/-- `ΧρημάτωνἉμάρτημα`: giving/taking fault pattern separating proper prodigality from
illiberality (Δ.1 1121a10-15, 1121b17-20). -/
inductive WealthFault where
  /-- `ὙπερβολὴΔόσεωςΚαὶἜλλειψιςΛήψεως`. -/
  | excessGivingDeficiencyTaking
  /-- `ἜλλειψιςΔόσεωςἪὙπερβολὴΛήψεως`. -/
  | deficiencyGivingOrExcessTaking
  deriving DecidableEq, Fintype

/-- `ΧρημάτωνΚακία`: proper prodigality and illiberality, in Δ.1 1121a10-b16 order. -/
inductive WealthVice where
  /-- `Ἀσωτία` (proper prodigality, Δ.1 1119b33-1120a4, 1121a12-30). -/
  | prodigality
  /-- `Ἀνελευθερία`. -/
  | illiberality
  deriving DecidableEq, Fintype

/-- Fault pattern to wealth vice (Δ.1 1121a10-15, 1121b17-20). -/
-- ethica:begin wealthVice
def wealthVice : WealthFault → WealthVice
  | .excessGivingDeficiencyTaking => .prodigality
  | .deficiencyGivingOrExcessTaking => .illiberality
-- ethica:end wealthVice

/-- Inverse map from wealth vice to fault pattern. -/
def WealthVice.fault : WealthVice → WealthFault
  | .prodigality => .excessGivingDeficiencyTaking
  | .illiberality => .deficiencyGivingOrExcessTaking

/-- Extreme on the giving axis matching Β.7's liberality triad (Β.7 1107b9-14, Δ.1 1121a12-15). -/
-- ethica:begin wealthViceExtreme
def WealthVice.extreme : WealthVice → Extreme
  | .prodigality => .excess
  | .illiberality => .deficiency
-- ethica:end wealthViceExtreme

/-- Whether the vice is easily curable (for proper prodigality, Δ.1 1121a20-21, 1121b12-13). -/
-- ethica:begin wealthViceEasilyCurable
def WealthVice.easilyCurable : WealthVice → Bool
  | .prodigality => true
  | .illiberality => false
-- ethica:end wealthViceEasilyCurable

/-- Whether the vice is more congenital to humans (Δ.1 1121b14-15). -/
-- ethica:begin wealthViceMoreCongenital
def WealthVice.moreCongenital : WealthVice → Bool
  | .prodigality => false
  | .illiberality => true
-- ethica:end wealthViceMoreCongenital

/-- Whether the vice benefits many (for proper prodigality, Δ.1 1121a27-30). -/
-- ethica:begin wealthViceBenefitsMany
def WealthVice.benefitsMany : WealthVice → Bool
  | .prodigality => true
  | .illiberality => false
-- ethica:end wealthViceBenefitsMany

/-- Whether the vice is more opposed to liberality (Δ.1 1122a13-16). -/
-- ethica:begin wealthViceMoreOpposed
def WealthVice.moreOpposedToLiberality : WealthVice → Bool
  | .prodigality => false
  | .illiberality => true
-- ethica:end wealthViceMoreOpposed

/-- Strict greater-evil ordering between illiberality and proper prodigality (Δ.1 1121a19-30,
1122a14-15). -/
-- ethica:begin wealthViceGreaterEvil
def WealthVice.greaterEvil : WealthVice × WealthVice → Bool
  | (.prodigality, .prodigality) => false
  | (.prodigality, .illiberality) => false
  | (.illiberality, .prodigality) => true
  | (.illiberality, .illiberality) => false
-- ethica:end wealthViceGreaterEvil

/-- Proper prodigality and illiberality biject with `WealthFault`, oppose each other on
curability, benefiting many, congenitality, and greater evil, and agree with Β.7's liberality
triad on `moreOpposed` (Β.7 1107b8-16, Δ.1 1121a10-b16, 1122a13-16). -/
theorem wealth_vice_division :
    (∀ f, (wealthVice f).fault = f) ∧
      (∀ v, wealthVice v.fault = v) ∧
      Fintype.card WealthVice = 2 ∧
      WealthVice.prodigality.extreme = .excess ∧
      WealthVice.illiberality.extreme = .deficiency ∧
      (∀ v : WealthVice, v.easilyCurable = true ↔ v = .prodigality) ∧
      (∀ v : WealthVice, v.benefitsMany = true ↔ v = .prodigality) ∧
      (∀ v : WealthVice, v.moreCongenital = true ↔ v = .illiberality) ∧
      (∀ v : WealthVice, v.moreOpposedToLiberality = true ↔ v = .illiberality) ∧
      (∀ v : WealthVice,
        v.moreOpposedToLiberality = true ↔ Triad.moreOpposed .liberality = some v.extreme) ∧
      (∀ a b : WealthVice,
        WealthVice.greaterEvil (a, b) = true ↔ a = .illiberality ∧ b = .prodigality) := by
  decide

/-- `ἈνελευθερίαςΜέρος`: the two separable parts of illiberality, in Δ.1 1121b17-1122a13 order. -/
inductive IlliberalityPart where
  /-- `ἜλλειψιςΔόσεως`. -/
  | deficiencyInGiving
  /-- `ὙπερβολὴΛήψεως`. -/
  | excessInTaking
  deriving DecidableEq, Fintype

/-- Wealth action to part of illiberality (Δ.1 1121b17-21). -/
-- ethica:begin illiberalityPart
def illiberalityPart : WealthAction → IlliberalityPart
  | .giving => .deficiencyInGiving
  | .taking => .excessInTaking
-- ethica:end illiberalityPart

/-- Inverse map from part of illiberality to wealth action. -/
def IlliberalityPart.action : IlliberalityPart → WealthAction
  | .deficiencyInGiving => .giving
  | .excessInTaking => .taking

/-- Extreme (deficiency or excess) of each part of illiberality (Δ.1 1121b18-19). -/
-- ethica:begin illiberalityPartExtreme
def IlliberalityPart.extreme : IlliberalityPart → Extreme
  | .deficiencyInGiving => .deficiency
  | .excessInTaking => .excess
-- ethica:end illiberalityPartExtreme

/-- Whether sordid love of gain (`αἰσχροκέρδεια`) is common to this part (Δ.1 1122a1-13). -/
-- ethica:begin illiberalityPartSordidGain
def IlliberalityPart.sordidGain : IlliberalityPart → Bool
  | .deficiencyInGiving => false
  | .excessInTaking => true
-- ethica:end illiberalityPartSordidGain

/-- The two separable parts of illiberality biject with `WealthAction`, assign opposite extremes
to giving vs taking, and uniquely mark excess in taking with sordid love of gain (Δ.1
1121b17-1122a13). -/
theorem illiberality_part_division :
    (∀ a, (illiberalityPart a).action = a) ∧
      (∀ p, illiberalityPart p.action = p) ∧
      Fintype.card IlliberalityPart = 2 ∧
      IlliberalityPart.deficiencyInGiving.extreme = .deficiency ∧
      IlliberalityPart.excessInTaking.extreme = .excess ∧
      (∀ p : IlliberalityPart, p.sordidGain = true ↔ p = .excessInTaking) := by
  decide

/-- `ΠρὸςΑἰδῶΣχέσις`: living by passion restrained by shame vs doing nothing shameful (Δ.9
1128b15-21). -/
inductive ShameAgeRelation where
  /-- `ΠάθειΖῶνΚωλύεται`. -/
  | restrainedByShame
  /-- `ΟὐδὲνΔεῖΠράττεινΑἰσχρόν`. -/
  | shouldDoNothingShameful
  deriving DecidableEq, Fintype

/-- `ΑἰδοῦςἩλικία`: youth vs older age with respect to shame, in Δ.9 1128b15-21 order. -/
inductive ShameAge where
  /-- `Νέα`. -/
  | youth
  /-- `Πρεσβυτέρα`. -/
  | older
  deriving DecidableEq, Fintype

/-- Relation to shame to age group (Δ.9 1128b15-21). -/
-- ethica:begin shameAge
def shameAge : ShameAgeRelation → ShameAge
  | .restrainedByShame => .youth
  | .shouldDoNothingShameful => .older
-- ethica:end shameAge

/-- Inverse map from age group to relation to shame. -/
def ShameAge.relation : ShameAge → ShameAgeRelation
  | .youth => .restrainedByShame
  | .older => .shouldDoNothingShameful

/-- Whether shame befits this age (Δ.9 1128b15-16). -/
-- ethica:begin shameAgeBefits
def ShameAge.befitsShame : ShameAge → Bool
  | .youth => true
  | .older => false
-- ethica:end shameAgeBefits

/-- Whether we praise a shamefast person of this age (Δ.9 1128b18-20). -/
-- ethica:begin shameAgePraised
def ShameAge.praisedWhenShamefast : ShameAge → Bool
  | .youth => true
  | .older => false
-- ethica:end shameAgePraised

/-- Youth and older age biject with `ShameAgeRelation`, and shame befits and is praised uniquely
in youth (Δ.9 1128b15-21). -/
theorem shame_age_division :
    (∀ r, (shameAge r).relation = r) ∧
      (∀ a, shameAge a.relation = a) ∧
      Fintype.card ShameAge = 2 ∧
      (∀ a : ShameAge, a.befitsShame = true ↔ a = .youth) ∧
      (∀ a : ShameAge, a.praisedWhenShamefast = true ↔ a = .youth) := by
  decide

/-- `ΑἰδοῦςΚρίσις`: passion conditionally decent vs state not conditional (Δ.9 1128b10-31). -/
inductive ShameVerdict where
  /-- `ΠάθοςἘξὙποθέσεως`. -/
  | passionConditional
  /-- `ἝξιςΟὐκἘξὙποθέσεως`. -/
  | stateUnconditional
  deriving DecidableEq, Fintype

/-- `ΑἰδὼςΚαὶἈρετή`: shame vs virtue in Δ.9 1128b10-33 order. -/
inductive ShameOrVirtue where
  /-- `Αἰδώς`. -/
  | shame
  /-- `Ἀρετή`. -/
  | virtue
  deriving DecidableEq, Fintype

/-- Verdict to shame or virtue (Δ.9 1128b10-31). -/
-- ethica:begin shameOrVirtue
def shameOrVirtue : ShameVerdict → ShameOrVirtue
  | .passionConditional => .shame
  | .stateUnconditional => .virtue
-- ethica:end shameOrVirtue

/-- Inverse map from shame or virtue to verdict. -/
def ShameOrVirtue.verdict : ShameOrVirtue → ShameVerdict
  | .shame => .passionConditional
  | .virtue => .stateUnconditional

/-- Soul occurrence in Β.5 (Δ.9 1128b10-16). -/
-- ethica:begin shameOrVirtueSoulOccurrence
def ShameOrVirtue.soulOccurrence : ShameOrVirtue → SoulOccurrence
  | .shame => .passion
  | .virtue => .state
-- ethica:end shameOrVirtueSoulOccurrence

/-- Whether it is a virtue (Δ.9 1128b10-11, 1128b30-31). -/
-- ethica:begin shameOrVirtueIsVirtue
def ShameOrVirtue.isVirtue : ShameOrVirtue → Bool
  | .shame => false
  | .virtue => true
-- ethica:end shameOrVirtueIsVirtue

/-- Whether it is decent only conditionally (`ἐξ ὑποθέσεως ἐπιεικές`, Δ.9 1128b28-31). -/
-- ethica:begin shameOrVirtueConditionalDecency
def ShameOrVirtue.conditionallyDecent : ShameOrVirtue → Bool
  | .shame => true
  | .virtue => false
-- ethica:end shameOrVirtueConditionalDecency

/-- Whether it belongs to the decent person (Δ.9 1128b21-31). -/
-- ethica:begin shameOrVirtueBelongsToDecent
def ShameOrVirtue.belongsToDecent : ShameOrVirtue → Bool
  | .shame => false
  | .virtue => true
-- ethica:end shameOrVirtueBelongsToDecent

/-- Shame and virtue biject with `ShameVerdict`, oppose each other on virtuehood, conditional
decency, and belonging to the decent person, and cohere with Β.5's `SoulOccurrence.virtueGenus`
(Β.5 1105b19-1106a13, Δ.9 1128b10-33). -/
theorem shame_or_virtue_division :
    (∀ v, (shameOrVirtue v).verdict = v) ∧
      (∀ x, shameOrVirtue x.verdict = x) ∧
      Fintype.card ShameOrVirtue = 2 ∧
      ShameOrVirtue.shame.soulOccurrence = .passion ∧
      ShameOrVirtue.virtue.soulOccurrence = .state ∧
      (∀ x : ShameOrVirtue, x.isVirtue = true ↔ x = .virtue) ∧
      (∀ x : ShameOrVirtue, x.conditionallyDecent = true ↔ x = .shame) ∧
      (∀ x : ShameOrVirtue, x.belongsToDecent = true ↔ x = .virtue) ∧
      (∀ x : ShameOrVirtue, x.isVirtue = x.soulOccurrence.virtueGenus) := by
  decide

/-! ## Irascible excesses, boastfulness, and self-deprecation (Δ.5, Δ.7) -/

/-- `ὈξείαςὈργῆςΤρόπος`: quick to cease vs sharp toward everything (Δ.5 1126a13-19). -/
inductive SharpAngerMode where
  /-- `ΤαχέωςΠαύεται`. -/
  | ceasesQuickly
  /-- `ΠρὸςΠᾶνΚαὶἘπὶΠαντί`. -/
  | atEverything
  deriving DecidableEq, Fintype

/-- `ΧρονίαςὈργῆςΤρόπος`: holds anger in vs unreconciled without vengeance (Δ.5 1126a19-29). -/
inductive LastingAngerMode where
  /-- `ΚατέχειΤὸνΘυμόν`. -/
  | suppressesSpirit
  /-- `ΟὐΔιαλλάττεταιἌνευΤιμωρίας`. -/
  | unreconciledWithoutVengeance
  deriving DecidableEq, Fintype

/-- `ὈργιλότητοςΤρόπος`: sharp vs lasting excess in anger (Δ.5 1126a13-29). -/
inductive IrascibleMode where
  /-- `Ὀξεῖα`. -/
  | sharp (mode : SharpAngerMode)
  /-- `Χρονία`. -/
  | lasting (mode : LastingAngerMode)
  deriving DecidableEq, Fintype

/-- `ὈργιλότητοςΕἶδος`: the four kinds of excess in anger, in Δ.5 1126a13-31 order. -/
inductive IrascibleKind where
  /-- `Ὀργίλοι`. -/
  | hotTempered
  /-- `Ἀκρόχολοι`. -/
  | choleric
  /-- `Πικροί`. -/
  | bitter
  /-- `Χαλεποί`. -/
  | badTempered
  deriving DecidableEq, Fintype

/-- Mode to irascible kind (Δ.5 1126a13-29). -/
-- ethica:begin irascibleKind
def irascibleKind : IrascibleMode → IrascibleKind
  | .sharp .ceasesQuickly => .hotTempered
  | .sharp .atEverything => .choleric
  | .lasting .suppressesSpirit => .bitter
  | .lasting .unreconciledWithoutVengeance => .badTempered
-- ethica:end irascibleKind

/-- Inverse map from irascible kind to mode. -/
def IrascibleKind.mode : IrascibleKind → IrascibleMode
  | .hotTempered => .sharp .ceasesQuickly
  | .choleric => .sharp .atEverything
  | .bitter => .lasting .suppressesSpirit
  | .badTempered => .lasting .unreconciledWithoutVengeance

/-- Whether anger ceases quickly, where explicitly stated (Δ.5 1126a15-29). -/
-- ethica:begin irascibleKindCeasesQuickly
def IrascibleKind.ceasesQuickly : IrascibleKind → Option Bool
  | .hotTempered => some true
  | .choleric => none
  | .bitter => some false
  | .badTempered => some false
-- ethica:end irascibleKindCeasesQuickly

/-- Whether anger lasts a long time, where explicitly stated (Δ.5 1126a15-28). -/
-- ethica:begin irascibleKindLongLasting
def IrascibleKind.longLasting : IrascibleKind → Option Bool
  | .hotTempered => some false
  | .choleric => none
  | .bitter => some true
  | .badTempered => some true
-- ethica:end irascibleKindLongLasting

/-- Whether excessively sharp toward everything and on every occasion (Δ.5 1126a18-19). -/
-- ethica:begin irascibleKindSharpAtEverything
def IrascibleKind.sharpAtEverything : IrascibleKind → Bool
  | .hotTempered => false
  | .choleric => true
  | .bitter => false
  | .badTempered => false
-- ethica:end irascibleKindSharpAtEverything

/-- Whether most burdensome to themselves and their closest friends (Δ.5 1126a25-26). -/
-- ethica:begin irascibleKindMostBurdensomeToSelf
def IrascibleKind.mostBurdensomeToSelf : IrascibleKind → Bool
  | .hotTempered => false
  | .choleric => false
  | .bitter => true
  | .badTempered => false
-- ethica:end irascibleKindMostBurdensomeToSelf

/-- Whether worse for living together (Δ.5 1126a30-31). -/
-- ethica:begin irascibleKindWorseToLiveWith
def IrascibleKind.worseToLiveWith : IrascibleKind → Bool
  | .hotTempered => false
  | .choleric => false
  | .bitter => false
  | .badTempered => true
-- ethica:end irascibleKindWorseToLiveWith

/-- The four kinds of excess in anger biject with `IrascibleMode`, leave cessation/duration open
for `choleric`, and pin each distinctive textual mark alongside `Triad.moreOpposed .mildness`
(Δ.5 1126a13-31). -/
theorem irascible_kind_division :
    (∀ m, (irascibleKind m).mode = m) ∧
      (∀ k, irascibleKind k.mode = k) ∧
      Fintype.card IrascibleKind = 4 ∧
      IrascibleKind.hotTempered.ceasesQuickly = some true ∧
      IrascibleKind.choleric.ceasesQuickly = none ∧
      IrascibleKind.bitter.ceasesQuickly = some false ∧
      IrascibleKind.badTempered.ceasesQuickly = some false ∧
      (∀ k : IrascibleKind, k.longLasting = k.ceasesQuickly.map (!·)) ∧
      (∀ k : IrascibleKind, k.sharpAtEverything = true ↔ k = .choleric) ∧
      (∀ k : IrascibleKind, k.mostBurdensomeToSelf = true ↔ k = .bitter) ∧
      (∀ k : IrascibleKind, k.worseToLiveWith = true ↔ k = .badTempered) ∧
      Triad.moreOpposed .mildness = some .excess := by
  decide

/-- `ἈλαζονείαςΤέλος`: aim of a purposeful boaster (Δ.7 1127b11-20). -/
inductive BoasterEnd where
  /-- `ΔόξαἪΤιμή`. -/
  | reputationOrHonour
  /-- `ἈργύριονἪΚέρδος`. -/
  | moneyOrGain
  deriving DecidableEq, Fintype

/-- `ἈλαζονείαςΑἰτία`: aimless vs purposeful boasting (Δ.7 1127b9-20). -/
inductive BoasterCause where
  /-- `ΜηδενὸςἝνεκα`. -/
  | forNoEnd
  /-- `ἝνεκάΤινος`. -/
  | forAnEnd (target : BoasterEnd)
  deriving DecidableEq, Fintype

/-- `ἈλαζόνοςΕἶδος`: the three kinds of boaster, in Δ.7 1127b9-14 order. -/
inductive BoasterKind where
  /-- `ΜηδενὸςἝνεκα`. -/
  | forNoEnd
  /-- `ΔόξηςἪΤιμῆς`. -/
  | forReputationOrHonour
  /-- `Ἀργυρίου`. -/
  | forMoney
  deriving DecidableEq, Fintype

/-- Cause to kind of boaster (Δ.7 1127b9-20). -/
-- ethica:begin boasterKind
def boasterKind : BoasterCause → BoasterKind
  | .forNoEnd => .forNoEnd
  | .forAnEnd .reputationOrHonour => .forReputationOrHonour
  | .forAnEnd .moneyOrGain => .forMoney
-- ethica:end boasterKind

/-- Inverse map from kind of boaster to cause. -/
def BoasterKind.cause : BoasterKind → BoasterCause
  | .forNoEnd => .forNoEnd
  | .forReputationOrHonour => .forAnEnd .reputationOrHonour
  | .forMoney => .forAnEnd .moneyOrGain

/-- Whether the boaster boasts for an ulterior end (Δ.7 1127a25-26, 1127b9-13). -/
-- ethica:begin boasterKindForAnEnd
def BoasterKind.forAnEnd : BoasterKind → Bool
  | .forNoEnd => false
  | .forReputationOrHonour => true
  | .forMoney => true
-- ethica:end boasterKindForAnEnd

/-- Whether the boaster seems foolish/vain rather than bad (Δ.7 1127b10-11). -/
-- ethica:begin boasterKindFoolishRatherThanBad
def BoasterKind.foolishRatherThanBad : BoasterKind → Bool
  | .forNoEnd => true
  | .forReputationOrHonour => false
  | .forMoney => false
-- ethica:end boasterKindFoolishRatherThanBad

/-- Explicit disgracefulness comparison between the two purposeful boasters (Δ.7 1127b11-13). -/
-- ethica:begin boasterKindMoreDisgraceful
def BoasterKind.moreDisgraceful : BoasterKind × BoasterKind → Bool
  | (.forNoEnd, .forNoEnd) => false
  | (.forNoEnd, .forReputationOrHonour) => false
  | (.forNoEnd, .forMoney) => false
  | (.forReputationOrHonour, .forNoEnd) => false
  | (.forReputationOrHonour, .forReputationOrHonour) => false
  | (.forReputationOrHonour, .forMoney) => false
  | (.forMoney, .forNoEnd) => false
  | (.forMoney, .forReputationOrHonour) => true
  | (.forMoney, .forMoney) => false
-- ethica:end boasterKindMoreDisgraceful

/-- The three kinds of boaster biject with `BoasterCause`, separate aimless vanity from
purposeful boasting, pin all nine cells of `moreDisgraceful`, and cohere with `Triad.moreOpposed
.truthfulness` (Δ.7 1127b9-22, 1127b31-32). -/
theorem boaster_kind_division :
    (∀ c, (boasterKind c).cause = c) ∧
      (∀ k, boasterKind k.cause = k) ∧
      Fintype.card BoasterKind = 3 ∧
      (∀ k : BoasterKind, k.forAnEnd = false ↔ k = .forNoEnd) ∧
      (∀ k : BoasterKind, k.foolishRatherThanBad = true ↔ k = .forNoEnd) ∧
      (∀ a b : BoasterKind,
        BoasterKind.moreDisgraceful (a, b) = true ↔ a = .forMoney ∧ b = .forReputationOrHonour) ∧
      Triad.moreOpposed .truthfulness = some .excess := by
  decide

/-- `ΕἰρωνείαςΤρόπος`: moderate irony on non-obvious matters vs small obvious matters (Δ.7
1127b22-31). -/
inductive IronyMode where
  /-- `ΜετρίωςΠερὶΜὴΦανερά`. -/
  | moderateNonObvious
  /-- `ΠερὶΜικρὰΚαὶΦανερά`. -/
  | smallAndObvious
  deriving DecidableEq, Fintype

/-- `ΕἴρωνοςΕἶδος`: moderate ironist vs mock-humble pretender, in Δ.7 1127b22-31 order. -/
inductive IronistKind where
  /-- `ΜετρίωςΕἰρωνευόμενος`. -/
  | moderate
  /-- `Βαυκοπανοῦργος`. -/
  | mockHumble
  deriving DecidableEq, Fintype

/-- Mode to kind of ironist (Δ.7 1127b22-31). -/
-- ethica:begin ironistKind
def ironistKind : IronyMode → IronistKind
  | .moderateNonObvious => .moderate
  | .smallAndObvious => .mockHumble
-- ethica:end ironistKind

/-- Inverse map from kind of ironist to mode. -/
def IronistKind.mode : IronistKind → IronyMode
  | .moderate => .moderateNonObvious
  | .mockHumble => .smallAndObvious

/-- Whether the ironist appears graceful/refined (Δ.7 1127b23, 1127b29-31). -/
-- ethica:begin ironistKindGraceful
def IronistKind.graceful : IronistKind → Bool
  | .moderate => true
  | .mockHumble => false
-- ethica:end ironistKindGraceful

/-- Whether this irony sometimes appears boastful, like Spartan dress (Δ.7 1127b27-29). -/
-- ethica:begin ironistKindAppearsBoastful
def IronistKind.appearsBoastful : IronistKind → Bool
  | .moderate => false
  | .mockHumble => true
-- ethica:end ironistKindAppearsBoastful

/-- Whether the first kind is more contemptible than the second (Δ.7 1127b26-27). -/
-- ethica:begin ironistKindMoreContemptible
def IronistKind.moreContemptible : IronistKind × IronistKind → Bool
  | (.moderate, .moderate) => false
  | (.moderate, .mockHumble) => false
  | (.mockHumble, .moderate) => true
  | (.mockHumble, .mockHumble) => false
-- ethica:end ironistKindMoreContemptible

/-- Moderate irony and mock-humility biject with `IronyMode` and oppose each other on grace,
apparent boastfulness, and being more contemptible (Δ.7 1127b22-31). -/
theorem ironist_kind_division :
    (∀ m, (ironistKind m).mode = m) ∧
      (∀ k, ironistKind k.mode = k) ∧
      Fintype.card IronistKind = 2 ∧
      (∀ k : IronistKind, k.graceful = true ↔ k = .moderate) ∧
      (∀ k : IronistKind, k.appearsBoastful = true ↔ k = .mockHumble) ∧
      (∀ a b : IronistKind,
        IronistKind.moreContemptible (a, b) = true ↔ a = .mockHumble ∧ b = .moderate) := by
  decide

/-! ## Friendship deception, dissolution, and goodwill vs fondness vs friendship (Ι.3, Ι.5) -/

/-- `ΔιαψεύσεωςΑἰτία`: self-error vs deceived by the other's pretence (Ι.3 1165b4-12). -/
inductive DeceptionCause where
  /-- `ΜηδὲνἘκείνουΠροσποιουμένου`. -/
  | noPretence
  /-- `ὙπὸΤῆςἘκείνουΠροσποιήσεως`. -/
  | byOtherPretence
  deriving DecidableEq, Fintype

/-- `ΦιλίαςΔιάψευσις`: self-deception vs deception by pretence, in Ι.3 1165b8-12 order. -/
inductive FriendshipDeception where
  /-- `ΑὐτοῦΔιάψευσις`. -/
  | selfError
  /-- `ἈπάτηΔιὰΠροσποιήσεως`. -/
  | deceivedByPretence
  deriving DecidableEq, Fintype

/-- Cause to kind of friendship deception (Ι.3 1165b4-12). -/
-- ethica:begin friendshipDeception
def friendshipDeception : DeceptionCause → FriendshipDeception
  | .noPretence => .selfError
  | .byOtherPretence => .deceivedByPretence
-- ethica:end friendshipDeception

/-- Inverse map from friendship deception to cause. -/
def FriendshipDeception.cause : FriendshipDeception → DeceptionCause
  | .selfError => .noPretence
  | .deceivedByPretence => .byOtherPretence

/-- Whether the mistaken friend should blame himself (Ι.3 1165b8-10). -/
-- ethica:begin friendshipDeceptionBlameSelf
def FriendshipDeception.blameSelf : FriendshipDeception → Bool
  | .selfError => true
  | .deceivedByPretence => false
-- ethica:end friendshipDeceptionBlameSelf

/-- Whether complaint against the other is justified (Ι.3 1165b10-12). -/
-- ethica:begin friendshipDeceptionJustComplaint
def FriendshipDeception.justComplaintAgainstOther : FriendshipDeception → Bool
  | .selfError => false
  | .deceivedByPretence => true
-- ethica:end friendshipDeceptionJustComplaint

/-- Self-error and deception by pretence biject with `DeceptionCause` and partition self-blame
against justified complaint (Ι.3 1165b4-12). -/
theorem friendship_deception_division :
    (∀ c, (friendshipDeception c).cause = c) ∧
      (∀ d, friendshipDeception d.cause = d) ∧
      Fintype.card FriendshipDeception = 2 ∧
      (∀ d : FriendshipDeception, d.blameSelf = true ↔ d = .selfError) ∧
      (∀ d : FriendshipDeception, d.justComplaintAgainstOther = !d.blameSelf) := by
  decide

/-- `ΜοχθηρίαςἼασις`: incurable vs curable badness in Ι.3 1165b17-20 order. -/
inductive BadnessCurability where
  /-- `Ἀνίατος`. -/
  | incurable
  /-- `Ἐπανορθώσιμος`. -/
  | curable
  deriving DecidableEq, Fintype

/-- `ΦίλουΜεταβολή`: how a non-abiding friend changes (Ι.3 1165b1-4, 1165b13-36). -/
inductive FriendChange where
  /-- `ἈπολείπειΤὸΧρήσιμονἪἩδύ`. -/
  | utilityOrPleasureCeases
  /-- `ΜοχθηρὸςΓίνεται`. -/
  | becomesBad (curability : BadnessCurability)
  /-- `ΠολὺΔιαλλάττειΤῇἈρετῇ`. -/
  | wideVirtueGap
  deriving DecidableEq, Fintype

/-- `ΦιλίαςΔιάλυσις`: the four dissolution cases in Ι.3 1165b1-36 textual order. -/
inductive FriendshipDissolution where
  /-- `ἈπόλειψιςΧρησίμουἪἩδέος`. -/
  | utilityOrPleasureEnds
  /-- `ἈνίατοςΜοχθηρία`. -/
  | incurableBadness
  /-- `ἘπανορθώσιμοςΜοχθηρία`. -/
  | curableBadness
  /-- `ΜεγάληΔιάστασιςἈρετῆς`. -/
  | greatVirtueDivergence
  deriving DecidableEq, Fintype

/-- Friend change to dissolution case (Ι.3 1165b1-36). -/
-- ethica:begin friendshipDissolution
def friendshipDissolution : FriendChange → FriendshipDissolution
  | .utilityOrPleasureCeases => .utilityOrPleasureEnds
  | .becomesBad .incurable => .incurableBadness
  | .becomesBad .curable => .curableBadness
  | .wideVirtueGap => .greatVirtueDivergence
-- ethica:end friendshipDissolution

/-- Inverse map from dissolution case to friend change. -/
def FriendshipDissolution.change : FriendshipDissolution → FriendChange
  | .utilityOrPleasureEnds => .utilityOrPleasureCeases
  | .incurableBadness => .becomesBad .incurable
  | .curableBadness => .becomesBad .curable
  | .greatVirtueDivergence => .wideVirtueGap

/-- Whether immediate dissolution is reasonable (Ι.3 1165b1-4, 1165b17-31). -/
-- ethica:begin friendshipDissolutionImmediateReasonable
def FriendshipDissolution.immediateDissolutionReasonable : FriendshipDissolution → Bool
  | .utilityOrPleasureEnds => true
  | .incurableBadness => true
  | .curableBadness => false
  | .greatVirtueDivergence => true
-- ethica:end friendshipDissolutionImmediateReasonable

/-- Whether one should aid character restoration rather than dissolve (Ι.3 1165b18-20). -/
-- ethica:begin friendshipDissolutionAidCharacter
def FriendshipDissolution.aidCharacter : FriendshipDissolution → Bool
  | .utilityOrPleasureEnds => false
  | .incurableBadness => false
  | .curableBadness => true
  | .greatVirtueDivergence => false
-- ethica:end friendshipDissolutionAidCharacter

/-- Whether consideration is owed for past friendship where explicitly stated (Ι.3 1165b31-36). -/
-- ethica:begin friendshipDissolutionOwePastConsideration
def FriendshipDissolution.owePastConsideration : FriendshipDissolution → Option Bool
  | .utilityOrPleasureEnds => none
  | .incurableBadness => none
  | .curableBadness => none
  | .greatVirtueDivergence => some true
-- ethica:end friendshipDissolutionOwePastConsideration

/-- The four friendship dissolution cases biject with `FriendChange`, isolate curable badness as
requiring character aid rather than immediate dissolution, and pin post-dissolution consideration
where explicitly decided (Ι.3 1165b1-36). -/
theorem friendship_dissolution_division :
    (∀ c, (friendshipDissolution c).change = c) ∧
      (∀ d, friendshipDissolution d.change = d) ∧
      Fintype.card FriendshipDissolution = 4 ∧
      (∀ d : FriendshipDissolution, d.aidCharacter = true ↔ d = .curableBadness) ∧
      (∀ d : FriendshipDissolution, d.immediateDissolutionReasonable = !d.aidCharacter) ∧
      FriendshipDissolution.utilityOrPleasureEnds.owePastConsideration = none ∧
      FriendshipDissolution.incurableBadness.owePastConsideration = none ∧
      FriendshipDissolution.curableBadness.owePastConsideration = none ∧
      FriendshipDissolution.greatVirtueDivergence.owePastConsideration = some true := by
  decide

/-- `ΕὐνοίαςΔιαφορά`: does not require intimacy vs requires intimacy and intensity vs prolonged
goodwill in intimacy (Ι.5 1166b30-1167a21). -/
inductive GoodwillDifferentia where
  /-- `ΟὐΔεῖταιΣυνηθείας`. -/
  | doesNotRequireIntimacy
  /-- `ΔεῖταιΣυνηθείαςΚαὶΔιατάσεως`. -/
  | requiresIntimacyAndIntensity
  /-- `ΧρονισθεῖσαΕὔνοιαἘνΣυνηθείᾳ`. -/
  | prolongedGoodwillInIntimacy
  deriving DecidableEq, Fintype

/-- `ΕὐνοίαςΤάξις`: goodwill, fondness, friendship in Ι.5 1166b30-1167a21. -/
inductive GoodwillRank where
  /-- `Εὔνοια`. -/
  | goodwill
  /-- `Φίλησις`. -/
  | fondness
  /-- `Φιλία`. -/
  | friendship
  deriving DecidableEq, Fintype

/-- Differentia to goodwill, fondness, or friendship (Ι.5 1166b30-1167a21). -/
-- ethica:begin goodwillRank
def goodwillRank : GoodwillDifferentia → GoodwillRank
  | .doesNotRequireIntimacy => .goodwill
  | .requiresIntimacyAndIntensity => .fondness
  | .prolongedGoodwillInIntimacy => .friendship
-- ethica:end goodwillRank

/-- Inverse map from goodwill, fondness, or friendship to differentia. -/
def GoodwillRank.differentia : GoodwillRank → GoodwillDifferentia
  | .goodwill => .doesNotRequireIntimacy
  | .fondness => .requiresIntimacyAndIntensity
  | .friendship => .prolongedGoodwillInIntimacy

/-- Whether intimacy (`συνήθεια`) is required (Ι.5 1166b31-35, 1167a11-12). -/
-- ethica:begin goodwillRankRequiresIntimacy
def GoodwillRank.requiresIntimacy : GoodwillRank → Bool
  | .goodwill => false
  | .fondness => true
  | .friendship => true
-- ethica:end goodwillRankRequiresIntimacy

/-- Whether it can arise suddenly (`ἐκ προσπαίου`, Ι.5 1166b34-1167a12). -/
-- ethica:begin goodwillRankArisesSuddenly
def GoodwillRank.arisesSuddenly : GoodwillRank → Bool
  | .goodwill => true
  | .fondness => false
  | .friendship => false
-- ethica:end goodwillRankArisesSuddenly

/-- Whether it can arise toward strangers (Ι.5 1166b31-35). -/
-- ethica:begin goodwillRankTowardStrangers
def GoodwillRank.towardStrangers : GoodwillRank → Bool
  | .goodwill => true
  | .fondness => false
  | .friendship => false
-- ethica:end goodwillRankTowardStrangers

/-- Whether it is the inactive beginning of friendship (Ι.5 1167a3-4, 1167a10-11). -/
-- ethica:begin goodwillRankBeginningOfFriendship
def GoodwillRank.beginningOfFriendship : GoodwillRank → Bool
  | .goodwill => true
  | .fondness => false
  | .friendship => false
-- ethica:end goodwillRankBeginningOfFriendship

/-- Whether intensity and desire belong to it where Ι.5 explicitly pronounces (Ι.5 1166b33-34). -/
-- ethica:begin goodwillRankHasIntensityAndDesire
def GoodwillRank.hasIntensityAndDesire : GoodwillRank → Option Bool
  | .goodwill => some false
  | .fondness => some true
  | .friendship => none
-- ethica:end goodwillRankHasIntensityAndDesire

/-- Goodwill, fondness, and friendship biject with `GoodwillDifferentia`, separate goodwill as
not requiring intimacy and capable of arising suddenly or toward strangers, and pin
intensity/desire where explicitly decided (Ι.5 1166b30-1167a21). -/
theorem goodwill_rank_division :
    (∀ d, (goodwillRank d).differentia = d) ∧
      (∀ r, goodwillRank r.differentia = r) ∧
      Fintype.card GoodwillRank = 3 ∧
      (∀ r : GoodwillRank, r.requiresIntimacy = false ↔ r = .goodwill) ∧
      (∀ r : GoodwillRank, r.arisesSuddenly = true ↔ r = .goodwill) ∧
      (∀ r : GoodwillRank, r.towardStrangers = true ↔ r = .goodwill) ∧
      (∀ r : GoodwillRank, r.beginningOfFriendship = true ↔ r = .goodwill) ∧
      GoodwillRank.goodwill.hasIntensityAndDesire = some false ∧
      GoodwillRank.fondness.hasIntensityAndDesire = some true ∧
      GoodwillRank.friendship.hasIntensityAndDesire = none := by
  decide

/-! ## Reciprocity, suffering injustice, unjust distribution, and subjects of justice (Ε.5, Ε.9) -/

/-- `ἈντιπεπονθότοςΜέτρον`: simple equality vs diagonal proportional conjunction (Ε.5
1132b21-1133a12). -/
inductive ReciprocityMeasure where
  /-- `ΚατἸσότητα`. -/
  | byEquality
  /-- `ΚατὰΔιάμετρονΣύζευξις`. -/
  | diagonalConjunction
  deriving DecidableEq, Fintype

/-- `ἈντιπεπονθότοςΕἶδος`: simple vs proportional reciprocity in Ε.5 1132b21-1133a12 exposition
order. -/
inductive ReciprocityKind where
  /-- `Ἁπλῶς`. -/
  | simple
  /-- `ΚατἈναλογίαν`. -/
  | proportional
  deriving DecidableEq, Fintype

/-- Measure to kind of reciprocity (Ε.5 1132b21-1133a12). -/
-- ethica:begin reciprocityKind
def reciprocityKind : ReciprocityMeasure → ReciprocityKind
  | .byEquality => .simple
  | .diagonalConjunction => .proportional
-- ethica:end reciprocityKind

/-- Inverse map from kind of reciprocity to measure. -/
def ReciprocityKind.measure : ReciprocityKind → ReciprocityMeasure
  | .simple => .byEquality
  | .proportional => .diagonalConjunction

/-- Whether it holds exchange communities together (Ε.5 1132b31-34). -/
-- ethica:begin reciprocityKindHoldsExchange
def ReciprocityKind.holdsExchangeCommunities : ReciprocityKind → Bool
  | .simple => false
  | .proportional => true
-- ethica:end reciprocityKindHoldsExchange

/-- Whether return is effected by diagonal conjunction (Ε.5 1133a5-6). -/
-- ethica:begin reciprocityKindDiagonal
def ReciprocityKind.byDiagonalConjunction : ReciprocityKind → Bool
  | .simple => false
  | .proportional => true
-- ethica:end reciprocityKindDiagonal

/-- Whether it is reciprocity by equality rather than proportion (Ε.5 1132b32-33). -/
-- ethica:begin reciprocityKindByEquality
def ReciprocityKind.byEquality : ReciprocityKind → Bool
  | .simple => true
  | .proportional => false
-- ethica:end reciprocityKindByEquality

/-- Simple and proportional reciprocity biject with `ReciprocityMeasure` and oppose each other on
equality vs proportional diagonal exchange (Ε.5 1132b21-1133a12). -/
theorem reciprocity_kind_division :
    (∀ m, (reciprocityKind m).measure = m) ∧
      (∀ k, reciprocityKind k.measure = k) ∧
      Fintype.card ReciprocityKind = 2 ∧
      (∀ k : ReciprocityKind, k.holdsExchangeCommunities = true ↔ k = .proportional) ∧
      (∀ k : ReciprocityKind, k.byDiagonalConjunction = true ↔ k = .proportional) ∧
      (∀ k : ReciprocityKind, k.byEquality = true ↔ k = .simple) := by
  decide

/-- `ΠάθουςὍρος`: without an unjust agent or not against wish vs by an unjust agent against wish
(Ε.9 1136a23-b14). -/
inductive SufferingCondition where
  /-- `ἌνευἈδικοῦντοςἪΟὐΠαρὰΒούλησιν`. -/
  | noUnjustAgentOrNotAgainstWish
  /-- `ὙπὸἈδικοῦντοςΠαρὰΒούλησιν`. -/
  | byUnjustAgentAgainstWish
  deriving DecidableEq, Fintype

/-- `ἈδίκουΠάθος`: merely suffering unjust things vs suffering injustice (Ε.9 1136a23-b14). -/
inductive UnjustSuffering where
  /-- `ἌδικαΠάσχειν`. -/
  | sufferUnjustThings
  /-- `Ἀδικεῖσθαι`. -/
  | sufferInjustice
  deriving DecidableEq, Fintype

/-- Condition to kind of unjust suffering (Ε.9 1136a23-b14). -/
-- ethica:begin unjustSuffering
def unjustSuffering : SufferingCondition → UnjustSuffering
  | .noUnjustAgentOrNotAgainstWish => .sufferUnjustThings
  | .byUnjustAgentAgainstWish => .sufferInjustice
-- ethica:end unjustSuffering

/-- Inverse map from kind of unjust suffering to condition. -/
def UnjustSuffering.condition : UnjustSuffering → SufferingCondition
  | .sufferUnjustThings => .noUnjustAgentOrNotAgainstWish
  | .sufferInjustice => .byUnjustAgentAgainstWish

/-- Whether it can happen voluntarily to the sufferer (Ε.9 1136b5-14). -/
-- ethica:begin unjustSufferingCanBeVoluntary
def UnjustSuffering.canBeVoluntary : UnjustSuffering → Bool
  | .sufferUnjustThings => true
  | .sufferInjustice => false
-- ethica:end unjustSufferingCanBeVoluntary

/-- Whether it requires an unjust agent (Ε.9 1136a29-30, 1136b12-13). -/
-- ethica:begin unjustSufferingRequiresUnjustAgent
def UnjustSuffering.requiresUnjustAgent : UnjustSuffering → Bool
  | .sufferUnjustThings => false
  | .sufferInjustice => true
-- ethica:end unjustSufferingRequiresUnjustAgent

/-- Whether it requires being against the sufferer's wish (Ε.9 1136b3-14). -/
-- ethica:begin unjustSufferingRequiresAgainstWish
def UnjustSuffering.requiresAgainstWish : UnjustSuffering → Bool
  | .sufferUnjustThings => false
  | .sufferInjustice => true
-- ethica:end unjustSufferingRequiresAgainstWish

/-- Suffering unjust things and suffering injustice biject with `SufferingCondition`, and
suffering injustice uniquely rules out voluntariness while requiring an unjust agent and being
against wish (Ε.9 1136a23-b14). -/
theorem unjust_suffering_division :
    (∀ c, (unjustSuffering c).condition = c) ∧
      (∀ s, unjustSuffering s.condition = s) ∧
      Fintype.card UnjustSuffering = 2 ∧
      (∀ s : UnjustSuffering, s.canBeVoluntary = true ↔ s = .sufferUnjustThings) ∧
      (∀ s : UnjustSuffering, s.requiresUnjustAgent = true ↔ s = .sufferInjustice) ∧
      (∀ s : UnjustSuffering, s.requiresAgainstWish = true ↔ s = .sufferInjustice) := by
  decide

/-- `ΔιανομῆςἈρχή`: holds origin of distributive action vs holds excess share without origin
(Ε.9 1136b15-29). -/
inductive DistributionOrigin where
  /-- `ἜχειΤὴνἈρχὴνΤῆςΠράξεως`. -/
  | holdsActionOrigin
  /-- `ἜχειΤὸΠλέονἌνευΤῆςἈρχῆς`. -/
  | holdsExcessWithoutOrigin
  deriving DecidableEq, Fintype

/-- `ΔιανομῆςΜέρος`: knowing voluntary distributor vs recipient in unjust distribution (Ε.9
1136b15-29). -/
inductive DistributionParty where
  /-- `Διανέμων`. -/
  | distributor
  /-- `Λαμβάνων`. -/
  | recipient
  deriving DecidableEq, Fintype

/-- Origin to distribution party (Ε.9 1136b15-29). -/
-- ethica:begin distributionParty
def distributionParty : DistributionOrigin → DistributionParty
  | .holdsActionOrigin => .distributor
  | .holdsExcessWithoutOrigin => .recipient
-- ethica:end distributionParty

/-- Inverse map from distribution party to origin. -/
def DistributionParty.origin : DistributionParty → DistributionOrigin
  | .distributor => .holdsActionOrigin
  | .recipient => .holdsExcessWithoutOrigin

/-- Whether the origin of the distributive action lies in this party (Ε.9 1136b28-29). -/
-- ethica:begin distributionPartyHoldsOrigin
def DistributionParty.holdsOrigin : DistributionParty → Bool
  | .distributor => true
  | .recipient => false
-- ethica:end distributionPartyHoldsOrigin

/-- Whether this party always commits injustice in a knowing voluntary unjust distribution (Ε.9
1136b25-29). -/
-- ethica:begin distributionPartyAlwaysUnjust
def DistributionParty.alwaysCommitsInjustice : DistributionParty → Bool
  | .distributor => true
  | .recipient => false
-- ethica:end distributionPartyAlwaysUnjust

/-- Distributor and recipient biject with `DistributionOrigin`, and the distributor uniquely holds
the action's origin and always commits injustice in a knowing voluntary unjust distribution (Ε.9
1136b15-29). -/
theorem distribution_party_division :
    (∀ o, (distributionParty o).origin = o) ∧
      (∀ p, distributionParty p.origin = p) ∧
      Fintype.card DistributionParty = 2 ∧
      (∀ p : DistributionParty, p.holdsOrigin = true ↔ p = .distributor) ∧
      (∀ p : DistributionParty, p.alwaysCommitsInjustice = true ↔ p = .distributor) := by
  decide

/-- `ΠρὸςἉπλῶςἈγαθὰΣχέσις`: relation to unqualified goods (Ε.9 1137a26-30). -/
inductive UnqualifiedGoodsRelation where
  /-- `ΟὐκἜστινὙπερβολή`. -/
  | noExcess
  /-- `ΠάνταΒλάπτει`. -/
  | allHarm
  /-- `ΜέχριΤοῦὨφέλιμα`. -/
  | beneficialUpToLimit
  deriving DecidableEq, Fintype

/-- `ΔικαίουΔεκτικόν`: the three classes with respect to unqualified goods and justice in Ε.9
1137a26-30 order. -/
inductive JusticeSubject where
  /-- `ἌνευὙπερβολῆς`. -/
  | withoutExcess
  /-- `ἈνιάτωςΚακοί`. -/
  | incurablyBad
  /-- `ΜέχριΤοῦ`. -/
  | upToLimit
  deriving DecidableEq, Fintype

/-- Relation to unqualified goods to subject class (Ε.9 1137a26-30). -/
-- ethica:begin justiceSubject
def justiceSubject : UnqualifiedGoodsRelation → JusticeSubject
  | .noExcess => .withoutExcess
  | .allHarm => .incurablyBad
  | .beneficialUpToLimit => .upToLimit
-- ethica:end justiceSubject

/-- Inverse map from subject class to relation to unqualified goods. -/
def JusticeSubject.relation : JusticeSubject → UnqualifiedGoodsRelation
  | .withoutExcess => .noExcess
  | .incurablyBad => .allHarm
  | .upToLimit => .beneficialUpToLimit

/-- Whether justice exists among these beings (Ε.9 1137a26-30). -/
-- ethica:begin justiceSubjectHasJustice
def JusticeSubject.hasJustice : JusticeSubject → Bool
  | .withoutExcess => false
  | .incurablyBad => false
  | .upToLimit => true
-- ethica:end justiceSubjectHasJustice

/-- Whether unqualified goods admit excess and deficiency for them (Ε.9 1137a26-30). -/
-- ethica:begin justiceSubjectHasExcessAndDeficiency
def JusticeSubject.hasExcessAndDeficiency : JusticeSubject → Bool
  | .withoutExcess => false
  | .incurablyBad => false
  | .upToLimit => true
-- ethica:end justiceSubjectHasExcessAndDeficiency

/-- Whether no share of unqualified goods benefits them, all harming them (Ε.9 1137a28-29). -/
-- ethica:begin justiceSubjectNoShareBeneficial
def JusticeSubject.noShareBeneficial : JusticeSubject → Bool
  | .withoutExcess => false
  | .incurablyBad => true
  | .upToLimit => false
-- ethica:end justiceSubjectNoShareBeneficial

/-- The three classes receptive of unqualified goods biject with `UnqualifiedGoodsRelation`:
humans (`upToLimit`) uniquely admit excess/deficiency and justice, while the incurably bad
uniquely take no benefit from any share (Ε.9 1137a26-30). -/
theorem justice_subject_division :
    (∀ r, (justiceSubject r).relation = r) ∧
      (∀ s, justiceSubject s.relation = s) ∧
      Fintype.card JusticeSubject = 3 ∧
      (∀ s : JusticeSubject, s.hasJustice = true ↔ s = .upToLimit) ∧
      (∀ s : JusticeSubject, s.hasExcessAndDeficiency = true ↔ s = .upToLimit) ∧
      (∀ s : JusticeSubject, s.noShareBeneficial = true ↔ s = .incurablyBad) := by
  decide

/-! ## Magnificence and magnanimity (Δ.2, Δ.3) -/

/-- `ΧρημάτωνἈρετῆςΠεδίον`: all wealth actions vs large fitting expenditures alone (Δ.2
1122a20-29). -/
inductive WealthVirtueField where
  /-- `ΠᾶσαιἘνΧρήμασιΠράξεις`. -/
  | allWealthActions
  /-- `ΜεγάλαιΔαπάναιΜόνον`. -/
  | largeExpendituresOnly
  deriving DecidableEq, Fintype

/-- `ΠερὶΧρήματαἈρετή`: liberality vs magnificence, in Δ.2 1122a20-29 order. -/
inductive WealthVirtue where
  /-- `Ἐλευθεριότης`. -/
  | liberality
  /-- `Μεγαλοπρέπεια`. -/
  | magnificence
  deriving DecidableEq, Fintype

/-- Field to wealth virtue (Δ.2 1122a20-29). -/
-- ethica:begin wealthVirtue
def wealthVirtue : WealthVirtueField → WealthVirtue
  | .allWealthActions => .liberality
  | .largeExpendituresOnly => .magnificence
-- ethica:end wealthVirtue

/-- Inverse map from wealth virtue to field. -/
def WealthVirtue.field : WealthVirtue → WealthVirtueField
  | .liberality => .allWealthActions
  | .magnificence => .largeExpendituresOnly

/-- Whether the virtue extends to expenditure alone (Δ.2 1122a20-21). -/
-- ethica:begin wealthVirtueExpenditureOnly
def WealthVirtue.expenditureOnly : WealthVirtue → Bool
  | .liberality => false
  | .magnificence => true
-- ethica:end wealthVirtueExpenditureOnly

/-- Whether the virtue requires grand scale (`ἐν μεγέθει`, Δ.2 1122a22-28). -/
-- ethica:begin wealthVirtueInScale
def WealthVirtue.inGrandScale : WealthVirtue → Bool
  | .liberality => false
  | .magnificence => true
-- ethica:end wealthVirtueInScale

/-- Whether a poor person can possess this virtue (Δ.1 1120b7-11, Δ.2 1122b26-27). -/
-- ethica:begin wealthVirtuePossibleForPoor
def WealthVirtue.possibleForPoor : WealthVirtue → Bool
  | .liberality => true
  | .magnificence => false
-- ethica:end wealthVirtuePossibleForPoor

/-- One-way presupposition: the magnificent person is necessarily liberal, not conversely (Δ.2
1122a28-29, 1122b10-11). -/
-- ethica:begin wealthVirtuePresupposesOther
def WealthVirtue.presupposesOther : WealthVirtue × WealthVirtue → Bool
  | (.liberality, .liberality) => false
  | (.liberality, .magnificence) => false
  | (.magnificence, .liberality) => true
  | (.magnificence, .magnificence) => false
-- ethica:end wealthVirtuePresupposesOther

/-- Liberality and magnificence biject with `WealthVirtueField`, oppose each other on expenditure
restriction, grand scale, and availability to the poor, and pin the asymmetric presupposition
(Δ.2 1122a20-29, 1122b10-27). -/
theorem wealth_virtue_division :
    (∀ f, (wealthVirtue f).field = f) ∧
      (∀ v, wealthVirtue v.field = v) ∧
      Fintype.card WealthVirtue = 2 ∧
      (∀ v : WealthVirtue, v.expenditureOnly = true ↔ v = .magnificence) ∧
      (∀ v : WealthVirtue, v.inGrandScale = true ↔ v = .magnificence) ∧
      (∀ v : WealthVirtue, v.possibleForPoor = true ↔ v = .liberality) ∧
      (∀ a b : WealthVirtue,
        WealthVirtue.presupposesOther (a, b) = true ↔ a = .magnificence ∧ b = .liberality) := by
  decide

/-- `ΤιμιότητοςΜέτρον`: worth most in price vs great and noble (Δ.2 1122b14-18). -/
inductive WorthMeasure where
  /-- `ΤὸΠλείστουἌξιον`. -/
  | highestPrice
  /-- `ΤὸΜέγαΚαὶΚαλόν`. -/
  | greatAndNoble
  deriving DecidableEq, Fintype

/-- `ΚτῆμαΚαὶἜργον`: possession vs work in Δ.2 1122b14-18 order. -/
inductive PossessionOrWork where
  /-- `Κτῆμα`. -/
  | possession
  /-- `Ἔργον`. -/
  | work
  deriving DecidableEq, Fintype

/-- Worth measure to possession or work (Δ.2 1122b14-18). -/
-- ethica:begin possessionOrWork
def possessionOrWork : WorthMeasure → PossessionOrWork
  | .highestPrice => .possession
  | .greatAndNoble => .work
-- ethica:end possessionOrWork

/-- Inverse map from possession or work to worth measure. -/
def PossessionOrWork.measure : PossessionOrWork → WorthMeasure
  | .possession => .highestPrice
  | .work => .greatAndNoble

/-- Whether most prized by fetching the highest price (Δ.2 1122b15-16). -/
-- ethica:begin possessionOrWorkPrizedByPrice
def PossessionOrWork.prizedByPrice : PossessionOrWork → Bool
  | .possession => true
  | .work => false
-- ethica:end possessionOrWorkPrizedByPrice

/-- Whether its contemplation inspires wonder (Δ.2 1122b16-17). -/
-- ethica:begin possessionOrWorkWonderInContemplation
def PossessionOrWork.wonderInContemplation : PossessionOrWork → Bool
  | .possession => false
  | .work => true
-- ethica:end possessionOrWorkWonderInContemplation

/-- Whether magnificence in scale is its excellence (Δ.2 1122b17-18). -/
-- ethica:begin possessionOrWorkMagnificenceVirtue
def PossessionOrWork.magnificenceVirtue : PossessionOrWork → Bool
  | .possession => false
  | .work => true
-- ethica:end possessionOrWorkMagnificenceVirtue

/-- Possession and work biject with `WorthMeasure` and oppose each other on price value vs
admirable contemplation and magnificence (Δ.2 1122b14-18). -/
theorem possession_or_work_division :
    (∀ m, (possessionOrWork m).measure = m) ∧
      (∀ p, possessionOrWork p.measure = p) ∧
      Fintype.card PossessionOrWork = 2 ∧
      (∀ p : PossessionOrWork, p.prizedByPrice = true ↔ p = .possession) ∧
      (∀ p : PossessionOrWork, p.wonderInContemplation = true ↔ p = .work) ∧
      (∀ p : PossessionOrWork, p.magnificenceVirtue = true ↔ p = .work) := by
  decide

/-- `ΚατἈξίανΜέγεθος`: great vs small scale in accurate self-estimation (Δ.3 1123b1-6). -/
inductive AccurateWorthScale where
  /-- `Μεγάλων`. -/
  | great
  /-- `Μικρῶν`. -/
  | small
  deriving DecidableEq, Fintype

/-- `ἈξιώματοςΣχέσις`: worth vs self-estimation relation (Δ.3 1123b1-15). -/
inductive WorthRelation where
  /-- `ΚατἈξίαν`. -/
  | accordingToWorth (scale : AccurateWorthScale)
  /-- `ΜεγάλωνἈνάξιοςὬν`. -/
  | claimsGreatUnworthily
  /-- `ἘλαττόνωνἪἌξιος`. -/
  | claimsLessThanWorth
  deriving DecidableEq, Fintype

/-- `ἈξιώματοςἝξις`: the four self-estimation states in Δ.3 1123b1-15 order. -/
inductive WorthEstimation where
  /-- `Μεγαλόψυχος`. -/
  | magnanimous
  /-- `Σώφρων`. -/
  | temperate
  /-- `Χαῦνος`. -/
  | vain
  /-- `Μικρόψυχος`. -/
  | pusillanimous
  deriving DecidableEq, Fintype

/-- Relation to self-estimation state (Δ.3 1123b1-15). -/
-- ethica:begin worthEstimation
def worthEstimation : WorthRelation → WorthEstimation
  | .accordingToWorth .great => .magnanimous
  | .accordingToWorth .small => .temperate
  | .claimsGreatUnworthily => .vain
  | .claimsLessThanWorth => .pusillanimous
-- ethica:end worthEstimation

/-- Inverse map from self-estimation state to relation. -/
def WorthEstimation.relation : WorthEstimation → WorthRelation
  | .magnanimous => .accordingToWorth .great
  | .temperate => .accordingToWorth .small
  | .vain => .claimsGreatUnworthily
  | .pusillanimous => .claimsLessThanWorth

/-- Whether self-estimation is according to worth (Δ.3 1123b1-15). -/
-- ethica:begin worthEstimationAccordingToWorth
def WorthEstimation.accordingToWorth : WorthEstimation → Bool
  | .magnanimous => true
  | .temperate => true
  | .vain => false
  | .pusillanimous => false
-- ethica:end worthEstimationAccordingToWorth

/-- Whether extreme in scale yet intermediate in rightness (Δ.3 1123b6, 1123b13-15). -/
-- ethica:begin worthEstimationExtremeInScaleMeanInRightness
def WorthEstimation.extremeInScaleMeanInRightness : WorthEstimation → Bool
  | .magnanimous => true
  | .temperate => false
  | .vain => false
  | .pusillanimous => false
-- ethica:end worthEstimationExtremeInScaleMeanInRightness

/-- Whether the person is ignorant of himself (Δ.3 1125a17-28). -/
-- ethica:begin worthEstimationIgnorantOfSelf
def WorthEstimation.ignorantOfSelf : WorthEstimation → Bool
  | .magnanimous => false
  | .temperate => false
  | .vain => true
  | .pusillanimous => true
-- ethica:end worthEstimationIgnorantOfSelf

/-- Whether the person is considered foolish (`ἠλίθιος`, Δ.3 1123b2-4, 1125a23-28). -/
-- ethica:begin worthEstimationFoolish
def WorthEstimation.foolish : WorthEstimation → Bool
  | .magnanimous => false
  | .temperate => false
  | .vain => true
  | .pusillanimous => false
-- ethica:end worthEstimationFoolish

/-- The four self-estimation states biject with `WorthRelation`, partition accurate estimation
against self-ignorance, isolate `magnanimous` as extreme in scale yet mean in rightness, and
uniquely mark `vain` as foolish (Δ.3 1123b1-15, 1125a17-28). -/
theorem worth_estimation_division :
    (∀ r, (worthEstimation r).relation = r) ∧
      (∀ w, worthEstimation w.relation = w) ∧
      Fintype.card WorthEstimation = 4 ∧
      (∀ w : WorthEstimation, w.accordingToWorth = true ↔ w = .magnanimous ∨ w = .temperate) ∧
      (∀ w : WorthEstimation, w.ignorantOfSelf = !w.accordingToWorth) ∧
      (∀ w : WorthEstimation, w.extremeInScaleMeanInRightness = true ↔ w = .magnanimous) ∧
      (∀ w : WorthEstimation, w.foolish = true ↔ w = .vain) := by
  decide

/-- `ΜεγαλοψυχίαςΚακία`: pusillanimity and vanity, in Δ.3 1125a17-34 order. -/
inductive MagnanimityVice where
  /-- `Μικροψυχία`. -/
  | pusillanimity
  /-- `Χαυνότης`. -/
  | vanity
  deriving DecidableEq, Fintype

/-- Extreme to magnanimity vice (Δ.3 1125a17-34). -/
-- ethica:begin magnanimityVice
def magnanimityVice : Extreme → MagnanimityVice
  | .deficiency => .pusillanimity
  | .excess => .vanity
-- ethica:end magnanimityVice

/-- Inverse map from magnanimity vice to extreme. -/
def MagnanimityVice.extreme : MagnanimityVice → Extreme
  | .pusillanimity => .deficiency
  | .vanity => .excess

/-- Whether the vice is evildoing (`κακοποιός`, Δ.3 1125a17-19): neither. -/
-- ethica:begin magnanimityViceEvildoing
def MagnanimityVice.evildoing : MagnanimityVice → Bool
  | .pusillanimity => false
  | .vanity => false
-- ethica:end magnanimityViceEvildoing

/-- Whether the vice is more opposed to magnanimity (Δ.3 1125a32-34). -/
-- ethica:begin magnanimityViceMoreOpposed
def MagnanimityVice.moreOpposed : MagnanimityVice → Bool
  | .pusillanimity => true
  | .vanity => false
-- ethica:end magnanimityViceMoreOpposed

/-- Strict worse-than ordering between pusillanimity and vanity (Δ.3 1125a32-34). -/
-- ethica:begin magnanimityViceWorse
def MagnanimityVice.worse : MagnanimityVice × MagnanimityVice → Bool
  | (.pusillanimity, .pusillanimity) => false
  | (.pusillanimity, .vanity) => true
  | (.vanity, .pusillanimity) => false
  | (.vanity, .vanity) => false
-- ethica:end magnanimityViceWorse

/-- Pusillanimity and vanity biject with `Extreme`, neither is evildoing, pusillanimity is worse
and more opposed to magnanimity, and `moreOpposed` coheres with `Triad.moreOpposed .magnanimity`
(Β.7 1107b21-23, Δ.3 1125a17-34). -/
theorem magnanimity_vice_division :
    (∀ e, (magnanimityVice e).extreme = e) ∧
      (∀ v, magnanimityVice v.extreme = v) ∧
      Fintype.card MagnanimityVice = 2 ∧
      (∀ v : MagnanimityVice, v.evildoing = false) ∧
      (∀ v : MagnanimityVice, v.moreOpposed = true ↔ v = .pusillanimity) ∧
      (∀ v : MagnanimityVice, v.moreOpposed = true ↔ Triad.moreOpposed .magnanimity = some v.extreme) ∧
      (∀ a b : MagnanimityVice,
        MagnanimityVice.worse (a, b) = true ↔ a = .pusillanimity ∧ b = .vanity) := by
  decide

/-! ## Social intercourse, flattery, comedy, and the three social means (Δ.6, Δ.8) -/

/-- `ΤοῦΣτέργεινΠαρουσία`: without passion and affection vs with affection (Δ.6 1126b19-28). -/
inductive AffectionPresence where
  /-- `ἌνευΠάθουςΚαὶΤοῦΣτέργειν`. -/
  | withoutAffection
  /-- `ΜετὰΤοῦΣτέργειν`. -/
  | withAffection
  deriving DecidableEq, Fintype

/-- `ὉμιλίαΚαὶΦιλία`: unnamed social mean vs friendship proper, in Δ.6 1126b19-28 order. -/
inductive SocialOrFriendship where
  /-- `ΜέσηὉμιλίαςἝξις`. -/
  | socialMean
  /-- `Φιλία`. -/
  | friendship
  deriving DecidableEq, Fintype

/-- Affection presence to social mean or friendship (Δ.6 1126b19-28). -/
-- ethica:begin socialOrFriendship
def socialOrFriendship : AffectionPresence → SocialOrFriendship
  | .withoutAffection => .socialMean
  | .withAffection => .friendship
-- ethica:end socialOrFriendship

/-- Inverse map from social mean or friendship to affection presence. -/
def SocialOrFriendship.affection : SocialOrFriendship → AffectionPresence
  | .socialMean => .withoutAffection
  | .friendship => .withAffection

/-- Whether passion and affection belong to it (Δ.6 1126b21-24). -/
-- ethica:begin socialOrFriendshipWithAffection
def SocialOrFriendship.withAffection : SocialOrFriendship → Bool
  | .socialMean => false
  | .friendship => true
-- ethica:end socialOrFriendshipWithAffection

/-- Whether rendered alike toward strangers and acquaintances (Δ.6 1126b25-26). -/
-- ethica:begin socialOrFriendshipAlikeToStrangers
def SocialOrFriendship.alikeToStrangers : SocialOrFriendship → Bool
  | .socialMean => true
  | .friendship => false
-- ethica:end socialOrFriendshipAlikeToStrangers

/-- Whether unnamed in Δ.6 (Δ.6 1126b19-20, 1127a7). -/
-- ethica:begin socialOrFriendshipUnnamedInIV6
def SocialOrFriendship.unnamedInIV6 : SocialOrFriendship → Bool
  | .socialMean => true
  | .friendship => false
-- ethica:end socialOrFriendshipUnnamedInIV6

/-- The unnamed social mean and friendship biject with `AffectionPresence` and oppose each other
on passion/affection, equal bearing toward strangers, and unnamed status in Δ.6 (Δ.6
1126b19-28). -/
theorem social_or_friendship_division :
    (∀ a, (socialOrFriendship a).affection = a) ∧
      (∀ s, socialOrFriendship s.affection = s) ∧
      Fintype.card SocialOrFriendship = 2 ∧
      (∀ s : SocialOrFriendship, s.withAffection = true ↔ s = .friendship) ∧
      (∀ s : SocialOrFriendship, s.alikeToStrangers = true ↔ s = .socialMean) ∧
      (∀ s : SocialOrFriendship, s.unnamedInIV6 = true ↔ s = .socialMean) := by
  decide

/-- `ΣυνηδύνοντοςΤέλος`: aiming to please alone vs for money/advantage (Δ.6 1127a7-10). -/
inductive ExcessPleaserEnd where
  /-- `ΤοῦἩδὺςΕἶναιΜόνον`. -/
  | pleasingAlone
  /-- `ὨφελείαςΕἰςΧρήματα`. -/
  | monetaryAdvantage
  deriving DecidableEq, Fintype

/-- `ΣυνηδύνοντοςΕἶδος`: obsequious person vs flatterer, in Δ.6 1127a7-10 order. -/
inductive ExcessPleaserKind where
  /-- `Ἄρεσκος`. -/
  | obsequious
  /-- `Κόλαξ`. -/
  | flatterer
  deriving DecidableEq, Fintype

/-- End to kind of excessive pleaser (Δ.6 1127a7-10). -/
-- ethica:begin excessPleaserKind
def excessPleaserKind : ExcessPleaserEnd → ExcessPleaserKind
  | .pleasingAlone => .obsequious
  | .monetaryAdvantage => .flatterer
-- ethica:end excessPleaserKind

/-- Inverse map from kind of excessive pleaser to end. -/
def ExcessPleaserKind.pleaserEnd : ExcessPleaserKind → ExcessPleaserEnd
  | .obsequious => .pleasingAlone
  | .flatterer => .monetaryAdvantage

/-- Whether aiming to be pleasant for no other end (Δ.6 1127a7-8). -/
-- ethica:begin excessPleaserForNoOtherEnd
def ExcessPleaserKind.forNoOtherEnd : ExcessPleaserKind → Bool
  | .obsequious => true
  | .flatterer => false
-- ethica:end excessPleaserForNoOtherEnd

/-- Whether acting for monetary advantage (Δ.6 1127a8-10). -/
-- ethica:begin excessPleaserForMoney
def ExcessPleaserKind.forMoney : ExcessPleaserKind → Bool
  | .obsequious => false
  | .flatterer => true
-- ethica:end excessPleaserForMoney

/-- Obsequious and flatterer biject with `ExcessPleaserEnd` and partition aimless pleasing
against monetary motive (Δ.6 1127a7-10). -/
theorem excess_pleaser_kind_division :
    (∀ e, (excessPleaserKind e).pleaserEnd = e) ∧
      (∀ k, excessPleaserKind k.pleaserEnd = k) ∧
      Fintype.card ExcessPleaserKind = 2 ∧
      (∀ k : ExcessPleaserKind, k.forNoOtherEnd = true ↔ k = .obsequious) ∧
      (∀ k : ExcessPleaserKind, k.forMoney = !k.forNoOtherEnd) := by
  decide

/-- `ΓελοίουΤρόπος`: obscenity vs innuendo (Δ.8 1128a22-25). -/
inductive JestMode where
  /-- `Αἰσχρολογία`. -/
  | obscenity
  /-- `Ὑπόνοια`. -/
  | innuendo
  deriving DecidableEq, Fintype

/-- `ΚωμῳδίαςΕἶδος`: old vs new comedy, in Δ.8 1128a22-25 order. -/
inductive ComedyKind where
  /-- `Παλαιά`. -/
  | old
  /-- `Καινή`. -/
  | new
  deriving DecidableEq, Fintype

/-- Jest mode to kind of comedy (Δ.8 1128a22-25). -/
-- ethica:begin comedyKind
def comedyKind : JestMode → ComedyKind
  | .obscenity => .old
  | .innuendo => .new
-- ethica:end comedyKind

/-- Inverse map from kind of comedy to jest mode. -/
def ComedyKind.jestMode : ComedyKind → JestMode
  | .old => .obscenity
  | .new => .innuendo

/-- Whether obscenity was its source of laughter (Δ.8 1128a23). -/
-- ethica:begin comedyKindObscenity
def ComedyKind.usesObscenity : ComedyKind → Bool
  | .old => true
  | .new => false
-- ethica:end comedyKindObscenity

/-- Whether innuendo is rather its source of laughter (Δ.8 1128a23-24). -/
-- ethica:begin comedyKindRatherInnuendo
def ComedyKind.ratherInnuendo : ComedyKind → Bool
  | .old => false
  | .new => true
-- ethica:end comedyKindRatherInnuendo

/-- Strict superiority in decorum (`εὐσχημοσύνη`, Δ.8 1128a17-25). -/
-- ethica:begin comedyKindMoreDecorous
def ComedyKind.moreDecorous : ComedyKind × ComedyKind → Bool
  | (.old, .old) => false
  | (.old, .new) => false
  | (.new, .old) => true
  | (.new, .new) => false
-- ethica:end comedyKindMoreDecorous

/-- Old and new comedy biject with `JestMode`, oppose each other on obscenity vs innuendo, and
rank new comedy strictly higher in decorum (Δ.8 1128a17-25). -/
theorem comedy_kind_division :
    (∀ m, (comedyKind m).jestMode = m) ∧
      (∀ k, comedyKind k.jestMode = k) ∧
      Fintype.card ComedyKind = 2 ∧
      (∀ k : ComedyKind, k.usesObscenity = true ↔ k = .old) ∧
      (∀ k : ComedyKind, k.ratherInnuendo = true ↔ k = .new) ∧
      (∀ a b : ComedyKind,
        ComedyKind.moreDecorous (a, b) = true ↔ a = .new ∧ b = .old) := by
  decide

/-- `ἩδέοςΧώρα`: pleasure in amusement vs in the rest of life's intercourse (Δ.8 1128b7-9). -/
inductive SocialPleasureSphere where
  /-- `ἘνΠαιδιαῖς`. -/
  | inAmusement
  /-- `ἘνΤαῖςΚατὰΤὸνἌλλονΒίονὉμιλίαις`. -/
  | inOtherLifeIntercourse
  deriving DecidableEq, Fintype

/-- `ὉμιλίαςΠεδίον`: about truth vs about pleasure (Δ.8 1128b4-9). -/
inductive SocialField where
  /-- `ΠερὶἈλήθειαν`. -/
  | aboutTruth
  /-- `ΠερὶΤὸἩδύ`. -/
  | aboutPleasure (sphere : SocialPleasureSphere)
  deriving DecidableEq, Fintype

/-- `ὉμιλίαςΜεσότης`: the three social means in Δ.8 1128b4-9 order. -/
inductive SocialMean where
  /-- `Ἀλήθεια`. -/
  | truthfulness
  /-- `Εὐτραπελία`. -/
  | wittiness
  /-- `ΦιλίαἘνὉμιλίαις`. -/
  | friendliness
  deriving DecidableEq, Fintype

/-- Social field to social mean (Δ.8 1128b4-9). -/
-- ethica:begin socialMean
def socialMean : SocialField → SocialMean
  | .aboutTruth => .truthfulness
  | .aboutPleasure .inAmusement => .wittiness
  | .aboutPleasure .inOtherLifeIntercourse => .friendliness
-- ethica:end socialMean

/-- Inverse map from social mean to social field. -/
def SocialMean.field : SocialMean → SocialField
  | .truthfulness => .aboutTruth
  | .wittiness => .aboutPleasure .inAmusement
  | .friendliness => .aboutPleasure .inOtherLifeIntercourse

/-- Whether the social mean concerns pleasure rather than truth (Δ.8 1128b6-7). -/
-- ethica:begin socialMeanAboutPleasure
def SocialMean.aboutPleasure : SocialMean → Bool
  | .truthfulness => false
  | .wittiness => true
  | .friendliness => true
-- ethica:end socialMeanAboutPleasure

/-- Whether the social mean belongs to amusement (Δ.8 1128b7-8). -/
-- ethica:begin socialMeanInAmusement
def SocialMean.inAmusement : SocialMean → Bool
  | .truthfulness => false
  | .wittiness => true
  | .friendliness => false
-- ethica:end socialMeanInAmusement

/-- Corresponding triad in Β.7's table (Β.7 1108a9-30, Δ.6-8). -/
-- ethica:begin socialMeanTriad
def SocialMean.triad : SocialMean → Triad
  | .truthfulness => .truthfulness
  | .wittiness => .wittiness
  | .friendliness => .friendliness
-- ethica:end socialMeanTriad

/-- The three social means biject with `SocialField`, map each social mean to its exact Β.7 `Triad`
(`truthfulness`, `wittiness`, `friendliness`), and separate truth-based `truthfulness` (with
`moreOpposed = some .excess`) from the two pleasure-based means (with `moreOpposed = none`) (Β.7
1108a9-30, Δ.6-8, Δ.8 1128b4-9). -/
theorem social_mean_division :
    (∀ f, (socialMean f).field = f) ∧
      (∀ m, socialMean m.field = m) ∧
      Fintype.card SocialMean = 3 ∧
      (∀ m : SocialMean, m.aboutPleasure = false ↔ m = .truthfulness) ∧
      (∀ m : SocialMean, m.inAmusement = true ↔ m = .wittiness) ∧
      SocialMean.truthfulness.triad = .truthfulness ∧
      SocialMean.wittiness.triad = .wittiness ∧
      SocialMean.friendliness.triad = .friendliness ∧
      (∀ a b : SocialMean, a.triad = b.triad → a = b) ∧
      (∀ m : SocialMean,
        m.triad.moreOpposed = if m.aboutPleasure then none else some .excess) := by
  decide

/-! ## Equality reversal, loving vs being loved, communities, and benefactors (Θ.7-9, Ι.7) -/

/-- `ἸσότητοςΜέτρον`: proportional by worth vs quantitative equality (Θ.7 1158b29-33). -/
inductive EqualityMeasure where
  /-- `ΚατἈξίαν`. -/
  | byWorth
  /-- `ΚατὰΠοσόν`. -/
  | byQuantity
  deriving DecidableEq, Fintype

/-- `ἸσότητοςΤάξις`: justice vs friendship in Θ.7 1158b29-33 order. -/
inductive EqualityOrder where
  /-- `Δίκαιον`. -/
  | justice
  /-- `Φιλία`. -/
  | friendship
  deriving DecidableEq, Fintype

/-- Primary equality measure to sphere (Θ.7 1158b29-33). -/
-- ethica:begin equalityOrder
def equalityOrder : EqualityMeasure → EqualityOrder
  | .byWorth => .justice
  | .byQuantity => .friendship
-- ethica:end equalityOrder

/-- Inverse map from sphere to its primary equality measure. -/
def EqualityOrder.measure : EqualityOrder → EqualityMeasure
  | .justice => .byWorth
  | .friendship => .byQuantity

/-- Primary equality measure (`πρώτως`, Θ.7 1158b30-33). -/
-- ethica:begin equalityOrderPrimary
def EqualityOrder.primary : EqualityOrder → EqualityMeasure
  | .justice => .byWorth
  | .friendship => .byQuantity
-- ethica:end equalityOrderPrimary

/-- Secondary equality measure (`δευτέρως`, Θ.7 1158b30-33). -/
-- ethica:begin equalityOrderSecondary
def EqualityOrder.secondary : EqualityOrder → EqualityMeasure
  | .justice => .byQuantity
  | .friendship => .byWorth
-- ethica:end equalityOrderSecondary

/-- Justice and friendship biject with `EqualityMeasure` and exactly transpose primary and
secondary equality (Θ.7 1158b29-33). -/
theorem equality_order_division :
    (∀ m, (equalityOrder m).measure = m) ∧
      (∀ s, equalityOrder s.measure = s) ∧
      Fintype.card EqualityOrder = 2 ∧
      EqualityOrder.justice.primary = .byWorth ∧
      EqualityOrder.justice.secondary = .byQuantity ∧
      EqualityOrder.friendship.primary = .byQuantity ∧
      EqualityOrder.friendship.secondary = .byWorth ∧
      (∀ s : EqualityOrder, s.primary ≠ s.secondary) := by
  decide

/-- `ΦιλήσεωςΤρόπος`: resembles making/acting vs being acted on (Θ.8 1159a27-35, Ι.7 1168a19-20). -/
inductive LovingMode where
  /-- `ΠοιήσειἜοικεν`. -/
  | resemblesMaking
  /-- `ΤῷΠάσχεινἜοικεν`. -/
  | resemblesBeingActedOn
  deriving DecidableEq, Fintype

/-- `ΦιλήσεωςΜέρος`: loving vs being loved in Θ.8 1159a27-35 and Ι.7 1168a19-20 order. -/
inductive LovingSide where
  /-- `ΤὸΦιλεῖν`. -/
  | loving
  /-- `ΤὸΦιλεῖσθαι`. -/
  | beingLoved
  deriving DecidableEq, Fintype

/-- Loving mode to side (Θ.8 1159a27-35, Ι.7 1168a19-20). -/
-- ethica:begin lovingSide
def lovingSide : LovingMode → LovingSide
  | .resemblesMaking => .loving
  | .resemblesBeingActedOn => .beingLoved
-- ethica:end lovingSide

/-- Inverse map from side to loving mode. -/
def LovingSide.mode : LovingSide → LovingMode
  | .loving => .resemblesMaking
  | .beingLoved => .resemblesBeingActedOn

/-- Whether friendship lies more in this side (Θ.8 1159a27-28, 1159a33-34). -/
-- ethica:begin lovingSideFriendshipMoreIn
def LovingSide.friendshipMoreIn : LovingSide → Bool
  | .loving => true
  | .beingLoved => false
-- ethica:end lovingSideFriendshipMoreIn

/-- Whether this side seems to be the virtue of friends (Θ.8 1159a34-35). -/
-- ethica:begin lovingSideVirtueOfFriends
def LovingSide.virtueOfFriends : LovingSide → Bool
  | .loving => true
  | .beingLoved => false
-- ethica:end lovingSideVirtueOfFriends

/-- Whether this side seems close to being honoured (Θ.8 1159a15-16). -/
-- ethica:begin lovingSideCloseToBeingHonoured
def LovingSide.closeToBeingHonoured : LovingSide → Bool
  | .loving => false
  | .beingLoved => true
-- ethica:end lovingSideCloseToBeingHonoured

/-- Whether this side resembles making rather than being acted on (Ι.7 1168a19-20). -/
-- ethica:begin lovingSideResemblesMaking
def LovingSide.resemblesMaking : LovingSide → Bool
  | .loving => true
  | .beingLoved => false
-- ethica:end lovingSideResemblesMaking

/-- Loving and being loved biject with `LovingMode`, with friendship lying more in loving as the
virtue of friends resembling making, while being loved lies close to being honoured (Θ.8
1159a15-35, Ι.7 1168a19-20). -/
theorem loving_side_division :
    (∀ m, (lovingSide m).mode = m) ∧
      (∀ s, lovingSide s.mode = s) ∧
      Fintype.card LovingSide = 2 ∧
      (∀ s : LovingSide, s.friendshipMoreIn = true ↔ s = .loving) ∧
      (∀ s : LovingSide, s.virtueOfFriends = true ↔ s = .loving) ∧
      (∀ s : LovingSide, s.resemblesMaking = true ↔ s = .loving) ∧
      (∀ s : LovingSide, s.closeToBeingHonoured = true ↔ s = .beingLoved) := by
  decide

/-- `ΜερικῆςΚοινωνίαςΤέλος`: partial advantage vs pleasure (Θ.9 1160a14-21). -/
inductive PartialCommunityEnd where
  /-- `ΚατὰΜέρηΣυμφέρον`. -/
  | partialAdvantage
  /-- `Ἡδονή`. -/
  | pleasure
  deriving DecidableEq, Fintype

/-- `ΚοινωνίαςΣκοπός`: partial scope vs whole-life advantage (Θ.9 1160a8-30). -/
inductive CommunityAim where
  /-- `Μερικός`. -/
  | partialAim (aim : PartialCommunityEnd)
  /-- `ΕἰςἍπανταΤὸνΒίον`. -/
  | forWholeLife
  deriving DecidableEq, Fintype

/-- `ΚοινωνίαςΕἶδος`: partial-advantage, pleasure, and political communities in Θ.9 1160a14-29
order. -/
inductive CommunityKind where
  /-- `ΔιὰΣυμφέρονΚατὰΜέρη`. -/
  | partialAdvantage
  /-- `ΔιἩδονήν`. -/
  | pleasure
  /-- `Πολιτική`. -/
  | political
  deriving DecidableEq, Fintype

/-- Community aim to kind (Θ.9 1160a14-29). -/
-- ethica:begin communityKind
def communityKind : CommunityAim → CommunityKind
  | .partialAim .partialAdvantage => .partialAdvantage
  | .partialAim .pleasure => .pleasure
  | .forWholeLife => .political
-- ethica:end communityKind

/-- Inverse map from community kind to aim. -/
def CommunityKind.aim : CommunityKind → CommunityAim
  | .partialAdvantage => .partialAim .partialAdvantage
  | .pleasure => .partialAim .pleasure
  | .political => .forWholeLife

/-- Whether the community stands under the political community as a part (Θ.9 1160a8-9,
1160a21-22, 1160a28-29). -/
-- ethica:begin communityKindUnderPolitical
def CommunityKind.underPolitical : CommunityKind → Bool
  | .partialAdvantage => true
  | .pleasure => true
  | .political => false
-- ethica:end communityKindUnderPolitical

/-- Whether the community aims at advantage for the whole of life (Θ.9 1160a22-23). -/
-- ethica:begin communityKindForWholeLife
def CommunityKind.forWholeLife : CommunityKind → Bool
  | .partialAdvantage => false
  | .pleasure => false
  | .political => true
-- ethica:end communityKindForWholeLife

/-- Whether the community comes together for pleasure (Θ.9 1160a19-21). -/
-- ethica:begin communityKindForPleasure
def CommunityKind.forPleasure : CommunityKind → Bool
  | .partialAdvantage => false
  | .pleasure => true
  | .political => false
-- ethica:end communityKindForPleasure

/-- The three community kinds biject with `CommunityAim`: partial-advantage and pleasure
communities stand under the political community, which uniquely aims at the whole of life (Θ.9
1160a8-30). -/
theorem community_kind_division :
    (∀ a, (communityKind a).aim = a) ∧
      (∀ k, communityKind k.aim = k) ∧
      Fintype.card CommunityKind = 3 ∧
      (∀ k : CommunityKind, k.forWholeLife = true ↔ k = .political) ∧
      (∀ k : CommunityKind, k.underPolitical = !k.forWholeLife) ∧
      (∀ k : CommunityKind, k.forPleasure = true ↔ k = .pleasure) := by
  decide

/-- `ΕὐεργεσίαςΣχέσις`: having done well vs having been treated well (Ι.7 1167b17-1168a27). -/
inductive BenefactionRole where
  /-- `ΕὖΠοιήσας`. -/
  | didWell
  /-- `ΕὖΠαθών`. -/
  | treatedWell
  deriving DecidableEq, Fintype

/-- `ΕὐεργεσίαςΜέρος`: benefactor vs recipient in Ι.7 1167b17-1168a27 order. -/
inductive BenefactionParty where
  /-- `Εὐεργέτης`. -/
  | benefactor
  /-- `Εὐεργετηθείς`. -/
  | recipient
  deriving DecidableEq, Fintype

/-- Benefaction role to party (Ι.7 1167b17-1168a27). -/
-- ethica:begin benefactionParty
def benefactionParty : BenefactionRole → BenefactionParty
  | .didWell => .benefactor
  | .treatedWell => .recipient
-- ethica:end benefactionParty

/-- Inverse map from party to benefaction role. -/
def BenefactionParty.role : BenefactionParty → BenefactionRole
  | .benefactor => .didWell
  | .recipient => .treatedWell

/-- Whether this party loves the other more (Ι.7 1167b17-19, 1168a3-5). -/
-- ethica:begin benefactionPartyLovesMore
def BenefactionParty.lovesMore : BenefactionParty → Bool
  | .benefactor => true
  | .recipient => false
-- ethica:end benefactionPartyLovesMore

/-- Whether the action holds something noble for this party (Ι.7 1168a9-12). -/
-- ethica:begin benefactionPartyNobleInAction
def BenefactionParty.nobleInAction : BenefactionParty → Bool
  | .benefactor => true
  | .recipient => false
-- ethica:end benefactionPartyNobleInAction

/-- Whether the work endures for this party rather than passing away (Ι.7 1168a15-16). -/
-- ethica:begin benefactionPartyWorkEndures
def BenefactionParty.workEndures : BenefactionParty → Bool
  | .benefactor => true
  | .recipient => false
-- ethica:end benefactionPartyWorkEndures

/-- Whether this party's role is effortful rather than effortless (Ι.7 1168a22-24). -/
-- ethica:begin benefactionPartyEffortful
def BenefactionParty.effortful : BenefactionParty → Bool
  | .benefactor => true
  | .recipient => false
-- ethica:end benefactionPartyEffortful

/-- Benefactor and recipient biject with `BenefactionRole`, with the benefactor uniquely loving
more, holding what is noble in the action, keeping an enduring work, and bearing an effortful role
(Ι.7 1167b17-1168a27). -/
theorem benefaction_party_division :
    (∀ r, (benefactionParty r).role = r) ∧
      (∀ p, benefactionParty p.role = p) ∧
      Fintype.card BenefactionParty = 2 ∧
      (∀ p : BenefactionParty, p.lovesMore = true ↔ p = .benefactor) ∧
      (∀ p : BenefactionParty, p.nobleInAction = true ↔ p = .benefactor) ∧
      (∀ p : BenefactionParty, p.workEndures = true ↔ p = .benefactor) ∧
      (∀ p : BenefactionParty, p.effortful = true ↔ p = .benefactor) := by
  decide

/-! ## Sources of happiness and strokes of fortune (Α.9-10) -/

/-- `ΕὐδαιμονίαςΑἰτία`: proposed source by which happiness comes about (Α.9 1099b9-25). -/
inductive HappinessCause where
  /-- `ΜαθήσειἪἈσκήσει`. -/
  | byLearningOrExercise
  /-- `ΚατὰΘείανΜοῖραν`. -/
  | byDivineLot
  /-- `ΔιὰΤύχην`. -/
  | byChance
  deriving DecidableEq, Fintype

/-- `ΕὐδαιμονίαςΠηγή`: the three proposed sources of happiness in Α.9 1099b9-11 order. -/
inductive HappinessSource where
  /-- `ΜάθησιςΚαὶἌσκησις`. -/
  | learningAndExercise
  /-- `ΘείαΜοῖρα`. -/
  | divineLot
  /-- `Τύχη`. -/
  | chance
  deriving DecidableEq, Fintype

/-- Cause to happiness source (Α.9 1099b9-25). -/
-- ethica:begin happinessSource
def happinessSource : HappinessCause → HappinessSource
  | .byLearningOrExercise => .learningAndExercise
  | .byDivineLot => .divineLot
  | .byChance => .chance
-- ethica:end happinessSource

/-- Inverse map from happiness source to cause. -/
def HappinessSource.cause : HappinessSource → HappinessCause
  | .learningAndExercise => .byLearningOrExercise
  | .divineLot => .byDivineLot
  | .chance => .byChance

/-- Whether Α.9 judges this source reasonable (`some true`), deferred (`none`), or rejected
(`some false`) (Α.9 1099b11-25). -/
-- ethica:begin happinessSourceReasonable
def HappinessSource.reasonable : HappinessSource → Option Bool
  | .learningAndExercise => some true
  | .divineLot => none
  | .chance => some false
-- ethica:end happinessSourceReasonable

/-- Whether widely shared through learning and care (Α.9 1099b18-20). -/
-- ethica:begin happinessSourceWidelySharedByCare
def HappinessSource.widelySharedByCare : HappinessSource → Bool
  | .learningAndExercise => true
  | .divineLot => false
  | .chance => false
-- ethica:end happinessSourceWidelySharedByCare

/-- Whether deferred as more proper to another inquiry (Α.9 1099b13-14). -/
-- ethica:begin happinessSourceDeferredToOtherInquiry
def HappinessSource.deferredToOtherInquiry : HappinessSource → Bool
  | .learningAndExercise => false
  | .divineLot => true
  | .chance => false
-- ethica:end happinessSourceDeferredToOtherInquiry

/-- Whether entrusting the greatest and noblest thing to this source is gravely discordant (Α.9
1099b24-25). -/
-- ethica:begin happinessSourceGravelyDiscordant
def HappinessSource.gravelyDiscordant : HappinessSource → Bool
  | .learningAndExercise => false
  | .divineLot => false
  | .chance => true
-- ethica:end happinessSourceGravelyDiscordant

/-- The three sources of happiness biject with `HappinessCause` via exact cell mappings, with
learning/exercise judged reasonable and widely shared by care, divine lot deferred to another
inquiry (`none`), and chance rejected as gravely discordant (Α.9 1099b9-25). -/
theorem happiness_source_division :
    (∀ c, (happinessSource c).cause = c) ∧
      (∀ s, happinessSource s.cause = s) ∧
      Fintype.card HappinessSource = 3 ∧
      happinessSource .byLearningOrExercise = .learningAndExercise ∧
      happinessSource .byDivineLot = .divineLot ∧
      happinessSource .byChance = .chance ∧
      HappinessSource.learningAndExercise.reasonable = some true ∧
      HappinessSource.divineLot.reasonable = none ∧
      HappinessSource.chance.reasonable = some false ∧
      (∀ s : HappinessSource, s.widelySharedByCare = true ↔ s = .learningAndExercise) ∧
      (∀ s : HappinessSource, s.deferredToOtherInquiry = true ↔ s = .divineLot) ∧
      (∀ s : HappinessSource, s.gravelyDiscordant = true ↔ s = .chance) := by
  decide

/-- `ΜεγάληςΤύχηςΦορά`: favorable vs adverse direction of great strokes of fortune (Α.10
1100b25-29). -/
inductive GreatFortuneDirection where
  /-- `ΕὖΓινόμενα`. -/
  | favorable
  /-- `ἈνάπαλινΣυμβαίνοντα`. -/
  | adverse
  deriving DecidableEq, Fintype

/-- `ΤύχηςΜέγεθος`: small vs great and numerous strokes of fortune (Α.10 1100b22-30). -/
inductive FortuneScale where
  /-- `Μικρά`. -/
  | small
  /-- `ΜεγάλαΚαὶΠολλά`. -/
  | greatAndMany (dir : GreatFortuneDirection)
  deriving DecidableEq, Fintype

/-- `ΤύχηςΣύμβαμα`: small strokes, great good fortunes, and great misfortunes in Α.10 1100b22-30
order. -/
inductive FortuneEvent where
  /-- `Μικρά`. -/
  | small
  /-- `ΜεγάλαΕὐτυχήματα`. -/
  | greatGoodFortunes
  /-- `ΜεγάλαἈτυχήματα`. -/
  | greatMisfortunes
  deriving DecidableEq, Fintype

/-- Fortune scale to event class (Α.10 1100b22-30). -/
-- ethica:begin fortuneEvent
def fortuneEvent : FortuneScale → FortuneEvent
  | .small => .small
  | .greatAndMany .favorable => .greatGoodFortunes
  | .greatAndMany .adverse => .greatMisfortunes
-- ethica:end fortuneEvent

/-- Inverse map from fortune event to scale. -/
def FortuneEvent.scale : FortuneEvent → FortuneScale
  | .small => .small
  | .greatGoodFortunes => .greatAndMany .favorable
  | .greatMisfortunes => .greatAndMany .adverse

/-- Whether this class of fortune turns the balance of life (Α.10 1100b23-29, 1101a9-11). -/
-- ethica:begin fortuneEventTurnsLifeBalance
def FortuneEvent.turnsLifeBalance : FortuneEvent → Bool
  | .small => false
  | .greatGoodFortunes => true
  | .greatMisfortunes => true
-- ethica:end fortuneEventTurnsLifeBalance

/-- Whether this class makes life more blessed and adorns it (Α.10 1100b25-28). -/
-- ethica:begin fortuneEventMakesMoreBlessed
def FortuneEvent.makesMoreBlessed : FortuneEvent → Bool
  | .small => false
  | .greatGoodFortunes => true
  | .greatMisfortunes => false
-- ethica:end fortuneEventMakesMoreBlessed

/-- Whether this class weighs down and mars blessedness (Α.10 1100b28-30, 1101a6-11). -/
-- ethica:begin fortuneEventMarsBlessedness
def FortuneEvent.marsBlessedness : FortuneEvent → Bool
  | .small => false
  | .greatGoodFortunes => false
  | .greatMisfortunes => true
-- ethica:end fortuneEventMarsBlessedness

/-- Whether any stroke of fortune makes the blessed person wretched: never (Α.10 1100b33-35,
1101a6-8). -/
-- ethica:begin fortuneEventMakesBlessedWretched
def FortuneEvent.makesBlessedWretched : FortuneEvent → Bool
  | .small => false
  | .greatGoodFortunes => false
  | .greatMisfortunes => false
-- ethica:end fortuneEventMakesBlessedWretched

/-- The three classes of fortune biject with `FortuneScale` via exact cell mappings: small
strokes do not turn life's balance, great good fortunes adorn blessedness, great misfortunes mar
blessedness, and none ever makes the blessed person wretched (Α.10 1100b22-1101a13). -/
theorem fortune_event_division :
    (∀ s, (fortuneEvent s).scale = s) ∧
      (∀ e, fortuneEvent e.scale = e) ∧
      Fintype.card FortuneEvent = 3 ∧
      fortuneEvent .small = .small ∧
      fortuneEvent (.greatAndMany .favorable) = .greatGoodFortunes ∧
      fortuneEvent (.greatAndMany .adverse) = .greatMisfortunes ∧
      (∀ e : FortuneEvent, e.turnsLifeBalance = true ↔ e ≠ .small) ∧
      (∀ e : FortuneEvent, e.makesMoreBlessed = true ↔ e = .greatGoodFortunes) ∧
      (∀ e : FortuneEvent, e.marsBlessedness = true ↔ e = .greatMisfortunes) ∧
      (∀ e : FortuneEvent, e.makesBlessedWretched = false) := by
  decide

/-! ## Kinship/compact friendships, repayment, and conflicting obligations (Θ.12, Ι.1-2) -/

/-- `ΦιλίαςΔεσμός`: bond distinguishing friendships in communities (Θ.12 1161b11-18). -/
inductive FriendshipBond where
  /-- `Συγγένεια`. -/
  | kinship
  /-- `Ἑταιρεία`. -/
  | companionship
  /-- `ΟἷονΚαθὉμολογίαν`. -/
  | asByCompact
  deriving DecidableEq, Fintype

/-- `ἘνΚοινωνίᾳΦιλία`: kinship, comrade, and compact-like friendships in Θ.12 1161b11-18 order. -/
inductive CommunityFriendship where
  /-- `Συγγενική`. -/
  | kinship
  /-- `Ἑταιρική`. -/
  | comrade
  /-- `ΚαθὉμολογίαν`. -/
  | byCompact
  deriving DecidableEq, Fintype

/-- Friendship bond to community friendship class (Θ.12 1161b11-18). -/
-- ethica:begin communityFriendship
def communityFriendship : FriendshipBond → CommunityFriendship
  | .kinship => .kinship
  | .companionship => .comrade
  | .asByCompact => .byCompact
-- ethica:end communityFriendship

/-- Inverse map from community friendship class to bond. -/
def CommunityFriendship.bond : CommunityFriendship → FriendshipBond
  | .kinship => .kinship
  | .comrade => .companionship
  | .byCompact => .asByCompact

/-- Whether set apart from associations resembling compacts (Θ.12 1161b12-15). -/
-- ethica:begin communityFriendshipSetApart
def CommunityFriendship.setApartFromAssociations : CommunityFriendship → Bool
  | .kinship => true
  | .comrade => true
  | .byCompact => false
-- ethica:end communityFriendshipSetApart

/-- Whether appearing as if by compact (Θ.12 1161b13-16). -/
-- ethica:begin communityFriendshipByCompact
def CommunityFriendship.appearsByCompact : CommunityFriendship → Bool
  | .kinship => false
  | .comrade => false
  | .byCompact => true
-- ethica:end communityFriendshipByCompact

/-- Whether multiform and wholly dependent on paternal friendship (Θ.12 1161b16-18). -/
-- ethica:begin communityFriendshipDependsOnPaternal
def CommunityFriendship.dependsOnPaternal : CommunityFriendship → Bool
  | .kinship => true
  | .comrade => false
  | .byCompact => false
-- ethica:end communityFriendshipDependsOnPaternal

/-- The three Θ.12 1161b11-18 friendship classes biject with `FriendshipBond` via exact cell
mappings, setting kinship and comrade friendship apart from compact-like associations, with kinship
uniquely depending on paternal friendship. -/
theorem community_friendship_division :
    (∀ b, (communityFriendship b).bond = b) ∧
      (∀ f, communityFriendship f.bond = f) ∧
      Fintype.card CommunityFriendship = 3 ∧
      communityFriendship .kinship = .kinship ∧
      communityFriendship .companionship = .comrade ∧
      communityFriendship .asByCompact = .byCompact ∧
      (∀ f : CommunityFriendship, f.appearsByCompact = true ↔ f = .byCompact) ∧
      (∀ f : CommunityFriendship, f.setApartFromAssociations = !f.appearsByCompact) ∧
      (∀ f : CommunityFriendship, f.dependsOnPaternal = true ↔ f = .kinship) := by
  decide

/-- `ΣυγγενείαςΑἰτία`: ground of affinity across kinship relations (Θ.12 1161b18-1162a3). -/
inductive KinshipGround where
  /-- `ὩςἙαυτῶνΤι`. -/
  | asPartOfSelf
  /-- `ὩςἈπἘκείνων`. -/
  | asSprungFromThem
  /-- `ἘκΤῶνΑὐτῶν`. -/
  | fromSameParents
  /-- `ΔιἈρχηγοῦΚοινοῦ`. -/
  | throughCommonFounder
  deriving DecidableEq, Fintype

/-- `ΣυγγενείαςΣχέσις`: the four kinship relations in Θ.12 1161b18-1162a3 order. -/
inductive KinshipRelation where
  /-- `ΓονεῖςΠρὸςΤέκνα`. -/
  | parentsToChildren
  /-- `ΤέκναΠρὸςΓονεῖς`. -/
  | childrenToParents
  /-- `Ἀδελφοί`. -/
  | siblings
  /-- `ΛοιποὶΣυγγενεῖς`. -/
  | otherKin
  deriving DecidableEq, Fintype

/-- Kinship ground to relation (Θ.12 1161b18-1162a3). -/
-- ethica:begin kinshipRelation
def kinshipRelation : KinshipGround → KinshipRelation
  | .asPartOfSelf => .parentsToChildren
  | .asSprungFromThem => .childrenToParents
  | .fromSameParents => .siblings
  | .throughCommonFounder => .otherKin
-- ethica:end kinshipRelation

/-- Inverse map from kinship relation to ground. -/
def KinshipRelation.ground : KinshipRelation → KinshipGround
  | .parentsToChildren => .asPartOfSelf
  | .childrenToParents => .asSprungFromThem
  | .siblings => .fromSameParents
  | .otherKin => .throughCommonFounder

/-- Whether parents love their newborn offspring immediately upon birth, before the offspring gain
understanding or perception (Θ.12 1161b24-26; cf. Θ.12 1162a10-12 on siblings). -/
-- ethica:begin kinshipRelationLovesNewbornOffspring
def KinshipRelation.lovesNewbornOffspring : KinshipRelation → Bool
  | .parentsToChildren => true
  | .childrenToParents => false
  | .siblings => false
  | .otherKin => false
-- ethica:end kinshipRelationLovesNewbornOffspring

/-- Whether directed as toward a superior good, like humans toward gods (Θ.12 1162a4-7). -/
-- ethica:begin kinshipRelationTowardSuperiorGood
def KinshipRelation.towardSuperiorGood : KinshipRelation → Bool
  | .parentsToChildren => false
  | .childrenToParents => true
  | .siblings => false
  | .otherKin => false
-- ethica:end kinshipRelationTowardSuperiorGood

/-- Whether akin to comrade friendship (Θ.12 1161b33-35, 1162a9-10). -/
-- ethica:begin kinshipRelationLikeComrade
def KinshipRelation.likeComrade : KinshipRelation → Bool
  | .parentsToChildren => false
  | .childrenToParents => false
  | .siblings => true
  | .otherKin => false
-- ethica:end kinshipRelationLikeComrade

/-- Whether degree of affinity is measured by proximity to the common founder (Θ.12 1162a1-3). -/
-- ethica:begin kinshipRelationMeasuredByFounder
def KinshipRelation.measuredByFounder : KinshipRelation → Bool
  | .parentsToChildren => false
  | .childrenToParents => false
  | .siblings => false
  | .otherKin => true
-- ethica:end kinshipRelationMeasuredByFounder

/-- The four Θ.12 1161b18-1162a3 kinship relations biject with `KinshipGround` via exact cell
mappings and are uniquely separated by their four textual marks. -/
theorem kinship_relation_division :
    (∀ g, (kinshipRelation g).ground = g) ∧
      (∀ r, kinshipRelation r.ground = r) ∧
      Fintype.card KinshipRelation = 4 ∧
      kinshipRelation .asPartOfSelf = .parentsToChildren ∧
      kinshipRelation .asSprungFromThem = .childrenToParents ∧
      kinshipRelation .fromSameParents = .siblings ∧
      kinshipRelation .throughCommonFounder = .otherKin ∧
      (∀ r : KinshipRelation, r.lovesNewbornOffspring = true ↔ r = .parentsToChildren) ∧
      (∀ r : KinshipRelation, r.towardSuperiorGood = true ↔ r = .childrenToParents) ∧
      (∀ r : KinshipRelation, r.likeComrade = true ↔ r = .siblings) ∧
      (∀ r : KinshipRelation, r.measuredByFounder = true ↔ r = .otherKin) := by
  decide

/-- `ἈδιομολογήτουΔόσις`: unstipulated giving for the friend's own sake vs on terms of return (Ι.1
1164a33-b21). -/
inductive UnstipulatedGift where
  /-- `ΔιΑὐτούς`. -/
  | forTheirOwnSake
  /-- `ἘπίΤινι`. -/
  | onConditionOfReturn
  deriving DecidableEq, Fintype

/-- `ἈμοιβῆςΜέτρον`: repayment by choice vs by benefit received in Ι.1 1164a33-b21 order. -/
inductive RepaymentMeasure where
  /-- `ΚατὰΤὴνΠροαίρεσιν`. -/
  | byChoice
  /-- `ΚατὰΤὴνὨφέλειαν`. -/
  | byBenefit
  deriving DecidableEq, Fintype

/-- Unstipulated gift to repayment measure (Ι.1 1164a33-b21). -/
-- ethica:begin repaymentMeasure
def repaymentMeasure : UnstipulatedGift → RepaymentMeasure
  | .forTheirOwnSake => .byChoice
  | .onConditionOfReturn => .byBenefit
-- ethica:end repaymentMeasure

/-- Inverse map from repayment measure to unstipulated gift. -/
def RepaymentMeasure.gift : RepaymentMeasure → UnstipulatedGift
  | .byChoice => .forTheirOwnSake
  | .byBenefit => .onConditionOfReturn

/-- Whether those who give thus are free from complaints (Ι.1 1164a33-35). -/
-- ethica:begin repaymentMeasureFreeFromComplaints
def RepaymentMeasure.freeFromComplaints : RepaymentMeasure → Bool
  | .byChoice => true
  | .byBenefit => false
-- ethica:end repaymentMeasureFreeFromComplaints

/-- Whether return is measured by choice (Ι.1 1164b1-2). -/
-- ethica:begin repaymentMeasureByChoice
def RepaymentMeasure.measuredByChoice : RepaymentMeasure → Bool
  | .byChoice => true
  | .byBenefit => false
-- ethica:end repaymentMeasureByChoice

/-- Whether, absent agreement, the prior recipient justly sets the return (Ι.1 1164b6-10). -/
-- ethica:begin repaymentMeasureRecipientSetsIfUnagreed
def RepaymentMeasure.recipientSetsIfUnagreed : RepaymentMeasure → Bool
  | .byChoice => false
  | .byBenefit => true
-- ethica:end repaymentMeasureRecipientSetsIfUnagreed

/-- Whether value should be assessed at pre-receipt esteem rather than post-receipt (Ι.1
1164b20-21). -/
-- ethica:begin repaymentMeasureValueBeforeReceipt
def RepaymentMeasure.valueBeforeReceipt : RepaymentMeasure → Bool
  | .byChoice => false
  | .byBenefit => true
-- ethica:end repaymentMeasureValueBeforeReceipt

/-- The two Ι.1 1164a33-b21 unstipulated repayment measures biject with `UnstipulatedGift` via
exact cell mappings and partition complaint-free choice-based return against conditional benefit
valuation. -/
theorem repayment_measure_division :
    (∀ g, (repaymentMeasure g).gift = g) ∧
      (∀ m, repaymentMeasure m.gift = m) ∧
      Fintype.card RepaymentMeasure = 2 ∧
      repaymentMeasure .forTheirOwnSake = .byChoice ∧
      repaymentMeasure .onConditionOfReturn = .byBenefit ∧
      (∀ m : RepaymentMeasure, m.freeFromComplaints = true ↔ m = .byChoice) ∧
      (∀ m : RepaymentMeasure, m.measuredByChoice = true ↔ m = .byChoice) ∧
      (∀ m : RepaymentMeasure, m.recipientSetsIfUnagreed = true ↔ m = .byBenefit) ∧
      (∀ m : RepaymentMeasure, m.valueBeforeReceipt = true ↔ m = .byBenefit) := by
  decide

/-- `ΔόσεωςΣτάθμησις`: weighing a debt against a competing gift (Ι.2 1164b30-1165a4). -/
inductive GiftWeighing where
  /-- `Καθόλου`. -/
  | generally
  /-- `ὙπερτείνειΤῷΚαλῷἪἈναγκαίῳ`. -/
  | outweighedByNobleOrNecessary
  deriving DecidableEq, Fintype

/-- `ὈφειλήματοςΚρίσις`: repay debt vs lean toward the nobler or more necessary gift in Ι.2
1164b30-1165a4 order. -/
inductive DebtRuling where
  /-- `ἈποδοτέονΤὸὈφείλημα`. -/
  | repayDebt
  /-- `ΠρὸςΤὸΚαλὸνἪἈναγκαῖον`. -/
  | leanToNobleOrNecessary
  deriving DecidableEq, Fintype

/-- Gift weighing to debt ruling (Ι.2 1164b30-1165a4). -/
-- ethica:begin debtRuling
def debtRuling : GiftWeighing → DebtRuling
  | .generally => .repayDebt
  | .outweighedByNobleOrNecessary => .leanToNobleOrNecessary
-- ethica:end debtRuling

/-- Inverse map from debt ruling to gift weighing. -/
def DebtRuling.weighing : DebtRuling → GiftWeighing
  | .repayDebt => .generally
  | .leanToNobleOrNecessary => .outweighedByNobleOrNecessary

/-- Whether the debt takes precedence (Ι.2 1164b31-33, 1165a2-3). -/
-- ethica:begin debtRulingRepayDebt
def DebtRuling.mustRepayDebt : DebtRuling → Bool
  | .repayDebt => true
  | .leanToNobleOrNecessary => false
-- ethica:end debtRulingRepayDebt

/-- Whether this holds for the most part (Ι.2 1164b31-32, 1165a2-3). -/
-- ethica:begin debtRulingForTheMostPart
def DebtRuling.forTheMostPart : DebtRuling → Bool
  | .repayDebt => true
  | .leanToNobleOrNecessary => false
-- ethica:end debtRulingForTheMostPart

/-- Whether one should lean toward the nobler or more necessary gift (Ι.2 1165a3-4). -/
-- ethica:begin debtRulingLeanToNobleOrNecessary
def DebtRuling.leansToNobleOrNecessary : DebtRuling → Bool
  | .repayDebt => false
  | .leanToNobleOrNecessary => true
-- ethica:end debtRulingLeanToNobleOrNecessary

/-- The two Ι.2 1164b30-1165a4 rulings biject with `GiftWeighing` via exact cell mappings and
partition the default debt-repayment rule against overriding fineness or necessity. -/
theorem debt_ruling_division :
    (∀ w, (debtRuling w).weighing = w) ∧
      (∀ r, debtRuling r.weighing = r) ∧
      Fintype.card DebtRuling = 2 ∧
      debtRuling .generally = .repayDebt ∧
      debtRuling .outweighedByNobleOrNecessary = .leanToNobleOrNecessary ∧
      (∀ r : DebtRuling, r.mustRepayDebt = true ↔ r = .repayDebt) ∧
      (∀ r : DebtRuling, r.forTheMostPart = true ↔ r = .repayDebt) ∧
      (∀ r : DebtRuling, r.leansToNobleOrNecessary = !r.mustRepayDebt) := by
  decide

/-! ## Number of friends and need for friends in fortune and misfortune (Ι.10-11) -/

/-- `ΠλήθουςΜέτρον`: fitting bound on number of friends by kind (Ι.10 1170b23-1171a20). -/
inductive FriendNumberMeasure where
  /-- `ἹκανοὶΠρὸςΤὸνΒίον`. -/
  | sufficientForLife
  /-- `ὈλίγοιὩςἭδυσμα`. -/
  | fewAsSeasoning
  /-- `ὍσοιΕἰςΤὸΣυζῆνἹκανοί`. -/
  | enoughToLiveTogether
  /-- `ΠολλοὶΠολιτικῶς`. -/
  | manyAsCitizens
  deriving DecidableEq, Fintype

/-- `ΦίλωνΠλῆθος`: the four cases of friend quantity in Ι.10 1170b23-1171a20 order. -/
inductive FriendNumber where
  /-- `ΠρὸςΧρῆσιν`. -/
  | forUtility
  /-- `ΠρὸςἩδονήν`. -/
  | forPleasure
  /-- `Σπουδαῖοι`. -/
  | virtuous
  /-- `Πολιτικῶς`. -/
  | civic
  deriving DecidableEq, Fintype

/-- Measure to friend-number class (Ι.10 1170b23-1171a20). -/
-- ethica:begin friendNumber
def friendNumber : FriendNumberMeasure → FriendNumber
  | .sufficientForLife => .forUtility
  | .fewAsSeasoning => .forPleasure
  | .enoughToLiveTogether => .virtuous
  | .manyAsCitizens => .civic
-- ethica:end friendNumber

/-- Inverse map from friend-number class to measure. -/
def FriendNumber.measure : FriendNumber → FriendNumberMeasure
  | .forUtility => .sufficientForLife
  | .forPleasure => .fewAsSeasoning
  | .virtuous => .enoughToLiveTogether
  | .civic => .manyAsCitizens

/-- Whether returning services to many is laborious and surplus friends impede living well (Ι.10
1170b24-28). -/
-- ethica:begin friendNumberLaboriousForMany
def FriendNumber.laboriousForMany : FriendNumber → Bool
  | .forUtility => true
  | .forPleasure => false
  | .virtuous => false
  | .civic => false
-- ethica:end friendNumberLaboriousForMany

/-- Whether a few suffice like seasoning in food (Ι.10 1170b28-29). -/
-- ethica:begin friendNumberFewAsSeasoning
def FriendNumber.fewAsSeasoning : FriendNumber → Bool
  | .forUtility => false
  | .forPleasure => true
  | .virtuous => false
  | .civic => false
-- ethica:end friendNumberFewAsSeasoning

/-- Whether bounded by how many one can live together with (Ι.10 1171a1-10). -/
-- ethica:begin friendNumberBoundedByLivingTogether
def FriendNumber.boundedByLivingTogether : FriendNumber → Bool
  | .forUtility => false
  | .forPleasure => false
  | .virtuous => true
  | .civic => false
-- ethica:end friendNumberBoundedByLivingTogether

/-- Whether one can be friend to many politically without obsequiousness (Ι.10 1171a17-19). -/
-- ethica:begin friendNumberManyPolitically
def FriendNumber.manyPolitically : FriendNumber → Bool
  | .forUtility => false
  | .forPleasure => false
  | .virtuous => false
  | .civic => true
-- ethica:end friendNumberManyPolitically

/-- The four Ι.10 1170b23-1171a20 friend-number cases biject with `FriendNumberMeasure` via exact
cell mappings and are uniquely separated by their four textual marks. -/
theorem friend_number_division :
    (∀ m, (friendNumber m).measure = m) ∧
      (∀ n, friendNumber n.measure = n) ∧
      Fintype.card FriendNumber = 4 ∧
      friendNumber .sufficientForLife = .forUtility ∧
      friendNumber .fewAsSeasoning = .forPleasure ∧
      friendNumber .enoughToLiveTogether = .virtuous ∧
      friendNumber .manyAsCitizens = .civic ∧
      (∀ n : FriendNumber, n.laboriousForMany = true ↔ n = .forUtility) ∧
      (∀ n : FriendNumber, n.fewAsSeasoning = true ↔ n = .forPleasure) ∧
      (∀ n : FriendNumber, n.boundedByLivingTogether = true ↔ n = .virtuous) ∧
      (∀ n : FriendNumber, n.manyPolitically = true ↔ n = .civic) := by
  decide

/-- `ΤύχηςΚατάστασις`: misfortune vs good fortune (Ι.11 1171a21-b28). -/
inductive FortuneState where
  /-- `Ἀτυχία`. -/
  | misfortune
  /-- `Εὐτυχία`. -/
  | goodFortune
  deriving DecidableEq, Fintype

/-- `ΦίλωνΧρεία`: need for friends in misfortune vs good fortune in Ι.11 1171a22-27 order. -/
inductive FriendNeed where
  /-- `ἘνἈτυχίαις`. -/
  | inMisfortune
  /-- `ἘνΕὐτυχίαις`. -/
  | inGoodFortune
  deriving DecidableEq, Fintype

/-- Fortune state to friend need (Ι.11 1171a22-27). -/
-- ethica:begin friendNeed
def friendNeed : FortuneState → FriendNeed
  | .misfortune => .inMisfortune
  | .goodFortune => .inGoodFortune
-- ethica:end friendNeed

/-- Inverse map from friend need to fortune state. -/
def FriendNeed.state : FriendNeed → FortuneState
  | .inMisfortune => .misfortune
  | .inGoodFortune => .goodFortune

/-- Whether friends are more necessary here (Ι.11 1171a24-25). -/
-- ethica:begin friendNeedMoreNecessary
def FriendNeed.moreNecessary : FriendNeed → Bool
  | .inMisfortune => true
  | .inGoodFortune => false
-- ethica:end friendNeedMoreNecessary

/-- Whether having friends is finer here (Ι.11 1171a25-26). -/
-- ethica:begin friendNeedFiner
def FriendNeed.finer : FriendNeed → Bool
  | .inMisfortune => false
  | .inGoodFortune => true
-- ethica:end friendNeedFiner

/-- Whether friends' very presence is pleasant here: true in both (Ι.11 1171a27-28, 1171b27-28). -/
-- ethica:begin friendNeedPresencePleasant
def FriendNeed.presencePleasant : FriendNeed → Bool
  | .inMisfortune => true
  | .inGoodFortune => true
-- ethica:end friendNeedPresencePleasant

/-- Whether one should eagerly invite friends here (Ι.11 1171b15-17). -/
-- ethica:begin friendNeedInviteEagerly
def FriendNeed.inviteEagerly : FriendNeed → Bool
  | .inMisfortune => false
  | .inGoodFortune => true
-- ethica:end friendNeedInviteEagerly

/-- Whether one should go uninvited and eagerly to the friend here (Ι.11 1171b20-22). -/
-- ethica:begin friendNeedGoUninvitedEagerly
def FriendNeed.goUninvitedEagerly : FriendNeed → Bool
  | .inMisfortune => true
  | .inGoodFortune => false
-- ethica:end friendNeedGoUninvitedEagerly

/-- Need for friends in misfortune and good fortune bijects with `FortuneState` via exact cell
mappings: friends' presence is pleasant in both, misfortune is more necessary and calls for going
uninvited, while good fortune is finer and calls for eager invitation (Ι.11 1171a21-b28). -/
theorem friend_need_division :
    (∀ s, (friendNeed s).state = s) ∧
      (∀ n, friendNeed n.state = n) ∧
      Fintype.card FriendNeed = 2 ∧
      friendNeed .misfortune = .inMisfortune ∧
      friendNeed .goodFortune = .inGoodFortune ∧
      (∀ n : FriendNeed, n.moreNecessary = true ↔ n = .inMisfortune) ∧
      (∀ n : FriendNeed, n.finer = true ↔ n = .inGoodFortune) ∧
      (∀ n : FriendNeed, n.presencePleasant = true) ∧
      (∀ n : FriendNeed, n.inviteEagerly = true ↔ n = .inGoodFortune) ∧
      (∀ n : FriendNeed, n.goUninvitedEagerly = true ↔ n = .inMisfortune) := by
  decide

/-- `ΕἰςΕὐτυχίανΣκοπός`: cooperating vs receiving benefit in friends' good fortune (Ι.11
1171b22-25). -/
inductive GoodFortuneAim where
  /-- `Συνεργεῖν`. -/
  | cooperate
  /-- `Εὐπάθεια`. -/
  | receiveBenefit
  deriving DecidableEq, Fintype

/-- `ΠρὸςΕὐτυχίανΠαρουσία`: cooperating vs attending for benefit in Ι.11 1171b22-25 order. -/
inductive GoodFortunePresence where
  /-- `Συνεργῶν`. -/
  | cooperating
  /-- `ΠρὸςΕὐπάθειαν`. -/
  | forBenefit
  deriving DecidableEq, Fintype

/-- Good-fortune aim to mode of presence (Ι.11 1171b22-25). -/
-- ethica:begin goodFortunePresence
def goodFortunePresence : GoodFortuneAim → GoodFortunePresence
  | .cooperate => .cooperating
  | .receiveBenefit => .forBenefit
-- ethica:end goodFortunePresence

/-- Inverse map from mode of presence to good-fortune aim. -/
def GoodFortunePresence.aim : GoodFortunePresence → GoodFortuneAim
  | .cooperating => .cooperate
  | .forBenefit => .receiveBenefit

/-- Whether one should go eagerly (Ι.11 1171b22-24). -/
-- ethica:begin goodFortunePresenceGoEagerly
def GoodFortunePresence.goEagerly : GoodFortunePresence → Bool
  | .cooperating => true
  | .forBenefit => false
-- ethica:end goodFortunePresenceGoEagerly

/-- Whether one should go slowly (Ι.11 1171b24-25). -/
-- ethica:begin goodFortunePresenceGoSlowly
def GoodFortunePresence.goSlowly : GoodFortunePresence → Bool
  | .cooperating => false
  | .forBenefit => true
-- ethica:end goodFortunePresenceGoSlowly

/-- Attending a friend's good fortune bijects with `GoodFortuneAim` via exact cell mappings and
opposes eager cooperation against slowness in receiving benefit (Ι.11 1171b22-25). -/
theorem good_fortune_presence_division :
    (∀ a, (goodFortunePresence a).aim = a) ∧
      (∀ p, goodFortunePresence p.aim = p) ∧
      Fintype.card GoodFortunePresence = 2 ∧
      goodFortunePresence .cooperate = .cooperating ∧
      goodFortunePresence .receiveBenefit = .forBenefit ∧
      (∀ p : GoodFortunePresence, p.goEagerly = true ↔ p = .cooperating) ∧
      (∀ p : GoodFortunePresence, p.goSlowly = !p.goEagerly) := by
  decide

/-! ## Fearful things, human-scale fears, and the four states of courage (Γ.6-7) -/

/-- `ΦοβεροῦΣχέσις`: standing of fearful evils toward proper courage (Γ.6 1115a10-35). -/
inductive FearfulStanding where
  /-- `ΚαλὸνΦοβεῖσθαι`. -/
  | nobleToFear
  /-- `ΜὴΔιΑὑτὸνΠαρὰΘάνατον`. -/
  | notSelfCausedApartFromDeath
  /-- `ΜέγιστοςΚαὶΚάλλιστοςΚίνδυνος`. -/
  | greatestAndFinestDanger
  deriving DecidableEq, Fintype

/-- `ΦοβεροῦΕἶδος`: disgrace, poverty/disease, and noble death in war in Γ.6 1115a10-35 order. -/
inductive FearfulKind where
  /-- `Ἀδοξία`. -/
  | disgrace
  /-- `ΠενίαΚαὶΝόσος`. -/
  | povertyAndDisease
  /-- `ΚαλὸςΘάνατοςἘνΠολέμῳ`. -/
  | nobleDeathInWar
  deriving DecidableEq, Fintype

/-- Standing to kind of fearful evil (Γ.6 1115a10-35). -/
-- ethica:begin fearfulKind
def fearfulKind : FearfulStanding → FearfulKind
  | .nobleToFear => .disgrace
  | .notSelfCausedApartFromDeath => .povertyAndDisease
  | .greatestAndFinestDanger => .nobleDeathInWar
-- ethica:end fearfulKind

/-- Inverse map from fearful kind to standing. -/
def FearfulKind.standing : FearfulKind → FearfulStanding
  | .disgrace => .nobleToFear
  | .povertyAndDisease => .notSelfCausedApartFromDeath
  | .nobleDeathInWar => .greatestAndFinestDanger

/-- Whether it is noble to fear this and shameful not to (Γ.6 1115a12-14). -/
-- ethica:begin fearfulKindNobleToFearShamefulNot
def FearfulKind.nobleToFearShamefulNot : FearfulKind → Bool
  | .disgrace => true
  | .povertyAndDisease => false
  | .nobleDeathInWar => false
-- ethica:end fearfulKindNobleToFearShamefulNot

/-- Whether fearlessness here is called courage only by metaphor (Γ.6 1115a14-16). -/
-- ethica:begin fearfulKindCourageByMetaphor
def FearfulKind.courageByMetaphor : FearfulKind → Bool
  | .disgrace => true
  | .povertyAndDisease => false
  | .nobleDeathInWar => false
-- ethica:end fearfulKindCourageByMetaphor

/-- Whether fearlessness here is called courage by likeness (Γ.6 1115a18-22). -/
-- ethica:begin fearfulKindCourageByLikeness
def FearfulKind.courageByLikeness : FearfulKind → Bool
  | .disgrace => false
  | .povertyAndDisease => true
  | .nobleDeathInWar => false
-- ethica:end fearfulKindCourageByLikeness

/-- Whether the brave person in the strict sense concerns this (Γ.6 1115a24-35). -/
-- ethica:begin fearfulKindProperSphereOfCourage
def FearfulKind.properSphereOfCourage : FearfulKind → Bool
  | .disgrace => false
  | .povertyAndDisease => false
  | .nobleDeathInWar => true
-- ethica:end fearfulKindProperSphereOfCourage

/-- The three Γ.6 1115a10-35 kinds of fearful evils biject with `FearfulStanding` via exact cell
mappings, isolating noble death in war as courage's strict sphere while disgrace and
poverty/disease yield courage only by metaphor and by likeness. -/
theorem fearful_kind_division :
    (∀ s, (fearfulKind s).standing = s) ∧
      (∀ k, fearfulKind k.standing = k) ∧
      Fintype.card FearfulKind = 3 ∧
      fearfulKind .nobleToFear = .disgrace ∧
      fearfulKind .notSelfCausedApartFromDeath = .povertyAndDisease ∧
      fearfulKind .greatestAndFinestDanger = .nobleDeathInWar ∧
      (∀ k : FearfulKind, k.nobleToFearShamefulNot = true ↔ k = .disgrace) ∧
      (∀ k : FearfulKind, k.courageByMetaphor = true ↔ k = .disgrace) ∧
      (∀ k : FearfulKind, k.courageByLikeness = true ↔ k = .povertyAndDisease) ∧
      (∀ k : FearfulKind, k.properSphereOfCourage = true ↔ k = .nobleDeathInWar) := by
  decide

/-- `ΦοβεροῦΚλίμαξ`: beyond human power vs varying in degree on a human scale (Γ.7 1115b7-11). -/
inductive FearfulExtent where
  /-- `ὙπερβάλλειΤὴνἈνθρωπίνηνΔύναμιν`. -/
  | beyondHumanPower
  /-- `ΔιαφέρειΜεγέθειΚαὶΤῷΜᾶλλονΚαὶἮττον`. -/
  | variesInScaleAndDegree
  deriving DecidableEq, Fintype

/-- `ΦοβεροῦΜέτρον`: beyond human endurance vs human-scale terrors in Γ.7 1115b7-11 order. -/
inductive FearfulScale where
  /-- `ὙπὲρἌνθρωπον`. -/
  | beyondHuman
  /-- `ΚατἌνθρωπον`. -/
  | humanScale
  deriving DecidableEq, Fintype

/-- Extent to fearful scale (Γ.7 1115b7-11). -/
-- ethica:begin fearfulScale
def fearfulScale : FearfulExtent → FearfulScale
  | .beyondHumanPower => .beyondHuman
  | .variesInScaleAndDegree => .humanScale
-- ethica:end fearfulScale

/-- Inverse map from fearful scale to extent. -/
def FearfulScale.extent : FearfulScale → FearfulExtent
  | .beyondHuman => .beyondHumanPower
  | .humanScale => .variesInScaleAndDegree

/-- Whether fearful to every person of sound mind (Γ.7 1115b8-9). -/
-- ethica:begin fearfulScaleToEverySanePerson
def FearfulScale.fearfulToEverySanePerson : FearfulScale → Bool
  | .beyondHuman => true
  | .humanScale => false
-- ethica:end fearfulScaleToEverySanePerson

/-- Whether differing in magnitude and more-and-less (Γ.7 1115b9-10). -/
-- ethica:begin fearfulScaleVariesInDegree
def FearfulScale.variesInDegree : FearfulScale → Bool
  | .beyondHuman => false
  | .humanScale => true
-- ethica:end fearfulScaleVariesInDegree

/-- Superhuman and human-scale fears biject with `FearfulExtent` via exact cell mappings and
oppose universal terror for every sane person against variation in degree (Γ.7 1115b7-11). -/
theorem fearful_scale_division :
    (∀ e, (fearfulScale e).extent = e) ∧
      (∀ s, fearfulScale s.extent = s) ∧
      Fintype.card FearfulScale = 2 ∧
      fearfulScale .beyondHumanPower = .beyondHuman ∧
      fearfulScale .variesInScaleAndDegree = .humanScale ∧
      (∀ s : FearfulScale, s.fearfulToEverySanePerson = true ↔ s = .beyondHuman) ∧
      (∀ s : FearfulScale, s.variesInDegree = !s.fearfulToEverySanePerson) := by
  decide

/-- `ΠρὸςΦόβουςΚαὶΘάρρη`: stance toward fear and confidence (Γ.7 1115b17-1116a9). -/
inductive FearConfidenceStance where
  /-- `ΜέσωςΚαὶὩςΔεῖ`. -/
  | meanAsRight
  /-- `ὙπερβάλλωνΤῇἈφοβίᾳ`. -/
  | excessFearlessness
  /-- `ὙπερβάλλωνΤῷΘαρρεῖν`. -/
  | excessConfidence
  /-- `ὙπερβάλλωνΤῷΦοβεῖσθαι`. -/
  | excessFear
  deriving DecidableEq, Fintype

/-- `ΠερὶΦόβουςἝξις`: brave, unnamed fearless, rash, and cowardly in Γ.7 1115b17-1116a9 order. -/
inductive FearState where
  /-- `Ἀνδρεῖος`. -/
  | brave
  /-- `ἈνώνυμοςἈφοβίᾳ`. -/
  | unnamedFearless
  /-- `Θρασύς`. -/
  | rash
  /-- `Δειλός`. -/
  | cowardly
  deriving DecidableEq, Fintype

/-- Stance toward fear and confidence to character state (Γ.7 1115b17-1116a9). -/
-- ethica:begin fearState
def fearState : FearConfidenceStance → FearState
  | .meanAsRight => .brave
  | .excessFearlessness => .unnamedFearless
  | .excessConfidence => .rash
  | .excessFear => .cowardly
-- ethica:end fearState

/-- Inverse map from character state to stance. -/
def FearState.stance : FearState → FearConfidenceStance
  | .brave => .meanAsRight
  | .unnamedFearless => .excessFearlessness
  | .rash => .excessConfidence
  | .cowardly => .excessFear

/-- Whether enduring and acting for the sake of the noble (Γ.7 1115b12-13, 1115b23-24). -/
-- ethica:begin fearStateForTheNoble
def FearState.forTheNoble : FearState → Bool
  | .brave => true
  | .unnamedFearless => false
  | .rash => false
  | .cowardly => false
-- ethica:end fearStateForTheNoble

/-- Whether unnamed (Γ.7 1115b24-25, Β.7 1107b1-2). -/
-- ethica:begin fearStateUnnamed
def FearState.unnamed : FearState → Bool
  | .brave => false
  | .unnamedFearless => true
  | .rash => false
  | .cowardly => false
-- ethica:end fearStateUnnamed

/-- Whether precipitate before dangers yet retreating in them (Γ.7 1116a7-8). -/
-- ethica:begin fearStatePrecipitateBeforeDanger
def FearState.precipitateBeforeDanger : FearState → Bool
  | .brave => false
  | .unnamedFearless => false
  | .rash => true
  | .cowardly => false
-- ethica:end fearStatePrecipitateBeforeDanger

/-- Whether despondent and fearing everything (Γ.7 1116a2-3). -/
-- ethica:begin fearStateDespondent
def FearState.despondent : FearState → Bool
  | .brave => false
  | .unnamedFearless => false
  | .rash => false
  | .cowardly => true
-- ethica:end fearStateDespondent

/-- The four Γ.7 1115b17-1116a9 states around fear and confidence biject with
`FearConfidenceStance` via exact cell mappings, are uniquely separated by their four textual
marks, and cohere with Β.7's `Triad.hasUnnamedExcess .courage = true`. -/
theorem fear_state_division :
    (∀ s, (fearState s).stance = s) ∧
      (∀ f, fearState f.stance = f) ∧
      Fintype.card FearState = 4 ∧
      fearState .meanAsRight = .brave ∧
      fearState .excessFearlessness = .unnamedFearless ∧
      fearState .excessConfidence = .rash ∧
      fearState .excessFear = .cowardly ∧
      (∀ f : FearState, f.forTheNoble = true ↔ f = .brave) ∧
      (∀ f : FearState, f.unnamed = true ↔ f = .unnamedFearless) ∧
      (∀ f : FearState, f.precipitateBeforeDanger = true ↔ f = .rash) ∧
      (∀ f : FearState, f.despondent = true ↔ f = .cowardly) ∧
      Triad.hasUnnamedExcess .courage = true := by
  decide

/-! ## Opinions on pleasure, opposition modes, and per-se activities vs play (Κ.1-2, Κ.6) -/

/-- `ΦαυλότητοςΛόγος`: convinced vs tactical ground for calling pleasure utterly bad (Κ.1
1172a28-33). -/
inductive PleasureBadnessReason where
  /-- `Πεπεισμένοι`. -/
  | convinced
  /-- `ΠρὸςΤὸνΒίον`. -/
  | forLife
  deriving DecidableEq, Fintype

/-- `ΠερὶἩδονῆςΘέσις`: thesis held about pleasure (Κ.1 1172a27-33). -/
inductive PleasureThesis where
  /-- `Τἀγαθόν`. -/
  | theGood
  /-- `ΚομιδῇΦαῦλον`. -/
  | utterlyBad (reason : PleasureBadnessReason)
  deriving DecidableEq, Fintype

/-- `ἩδονῆςΔόξα`: the three opinions about pleasure in Κ.1 1172a27-33 order. -/
inductive PleasureOpinion where
  /-- `Τἀγαθόν`. -/
  | theGood
  /-- `ΚομιδῇΦαῦλονΠεπεισμένοι`. -/
  | utterlyBadConvinced
  /-- `ΚομιδῇΦαῦλονΠρὸςΤὸνΒίον`. -/
  | utterlyBadForLife
  deriving DecidableEq, Fintype

/-- Thesis to opinion about pleasure (Κ.1 1172a27-33). -/
-- ethica:begin pleasureOpinion
def pleasureOpinion : PleasureThesis → PleasureOpinion
  | .theGood => .theGood
  | .utterlyBad .convinced => .utterlyBadConvinced
  | .utterlyBad .forLife => .utterlyBadForLife
-- ethica:end pleasureOpinion

/-- Inverse map from pleasure opinion to thesis. -/
def PleasureOpinion.thesis : PleasureOpinion → PleasureThesis
  | .theGood => .theGood
  | .utterlyBadConvinced => .utterlyBad .convinced
  | .utterlyBadForLife => .utterlyBad .forLife

/-- Whether declaring pleasure utterly bad (Κ.1 1172a28-31). -/
-- ethica:begin pleasureOpinionCallsUtterlyBad
def PleasureOpinion.callsUtterlyBad : PleasureOpinion → Bool
  | .theGood => false
  | .utterlyBadConvinced => true
  | .utterlyBadForLife => true
-- ethica:end pleasureOpinionCallsUtterlyBad

/-- Whether convinced that pleasure is indeed bad (Κ.1 1172a28-29). -/
-- ethica:begin pleasureOpinionConvincedSo
def PleasureOpinion.convincedSo : PleasureOpinion → Bool
  | .theGood => false
  | .utterlyBadConvinced => true
  | .utterlyBadForLife => false
-- ethica:end pleasureOpinionConvincedSo

/-- Whether declaring pleasure bad even if it is not so, to bend people toward the mean (Κ.1
1172a29-33). -/
-- ethica:begin pleasureOpinionEvenIfNotSo
def PleasureOpinion.evenIfNotSo : PleasureOpinion → Bool
  | .theGood => false
  | .utterlyBadConvinced => false
  | .utterlyBadForLife => true
-- ethica:end pleasureOpinionEvenIfNotSo

/-- The three Κ.1 1172a27-33 opinions about pleasure biject with `PleasureThesis` via exact cell
mappings and partition the two opponents of pleasure into convinced vs tactical. -/
theorem pleasure_opinion_division :
    (∀ t, (pleasureOpinion t).thesis = t) ∧
      (∀ o, pleasureOpinion o.thesis = o) ∧
      Fintype.card PleasureOpinion = 3 ∧
      pleasureOpinion .theGood = .theGood ∧
      pleasureOpinion (.utterlyBad .convinced) = .utterlyBadConvinced ∧
      pleasureOpinion (.utterlyBad .forLife) = .utterlyBadForLife ∧
      (∀ o : PleasureOpinion, o.callsUtterlyBad = true ↔ o ≠ .theGood) ∧
      (∀ o : PleasureOpinion, o.convincedSo = true ↔ o = .utterlyBadConvinced) ∧
      (∀ o : PleasureOpinion, o.evenIfNotSo = true ↔ o = .utterlyBadForLife) := by
  decide

/-- `ΑἱρέσεωςΦαινόμενον`: observed pattern of choice and avoidance (Κ.2 1173a10-13). -/
inductive ChoiceAppearance where
  /-- `ἌμφωΦευκτά`. -/
  | bothAvoided
  /-- `ΜηδέτερονἪὉμοίως`. -/
  | neitherOrAlike
  /-- `ΤὴνΜὲνΦεύγουσιΤὴνΔΑἱροῦνται`. -/
  | oneAvoidedOneChosen
  deriving DecidableEq, Fintype

/-- `ἈντιθέσεωςΤρόπος`: modes of opposition between pleasure and pain in Κ.2 1173a10-13 order. -/
inductive OppositionMode where
  /-- `ἌμφωΚακά`. -/
  | bothBad
  /-- `ἌμφωΜηδέτερα`. -/
  | bothNeither
  /-- `ἈγαθὸνΚαὶΚακόν`. -/
  | goodAndBad
  deriving DecidableEq, Fintype

/-- Choice appearance to opposition mode (Κ.2 1173a10-13). -/
-- ethica:begin oppositionMode
def oppositionMode : ChoiceAppearance → OppositionMode
  | .bothAvoided => .bothBad
  | .neitherOrAlike => .bothNeither
  | .oneAvoidedOneChosen => .goodAndBad
-- ethica:end oppositionMode

/-- Inverse map from opposition mode to choice appearance. -/
def OppositionMode.appearance : OppositionMode → ChoiceAppearance
  | .bothBad => .bothAvoided
  | .bothNeither => .neitherOrAlike
  | .goodAndBad => .oneAvoidedOneChosen

/-- Whether true of pleasure and pain according to choice and avoidance (Κ.2 1173a9-13). -/
-- ethica:begin oppositionModeTrueOfPleasureAndPain
def OppositionMode.trueOfPleasureAndPain : OppositionMode → Bool
  | .bothBad => false
  | .bothNeither => false
  | .goodAndBad => true
-- ethica:end oppositionModeTrueOfPleasureAndPain

/-- Whether both opposites would have to be avoided (Κ.2 1173a10). -/
-- ethica:begin oppositionModeBothAvoided
def OppositionMode.bothAvoided : OppositionMode → Bool
  | .bothBad => true
  | .bothNeither => false
  | .goodAndBad => false
-- ethica:end oppositionModeBothAvoided

/-- Whether neither would be avoided, or both alike (Κ.2 1173a11). -/
-- ethica:begin oppositionModeNeitherOrAlike
def OppositionMode.neitherOrAlike : OppositionMode → Bool
  | .bothBad => false
  | .bothNeither => true
  | .goodAndBad => false
-- ethica:end oppositionModeNeitherOrAlike

/-- The three Κ.2 1173a10-13 opposition modes biject with `ChoiceAppearance` via exact cell
mappings and are uniquely separated by their three marks, with good-and-bad alone holding of
pleasure and pain. -/
theorem opposition_mode_division :
    (∀ a, (oppositionMode a).appearance = a) ∧
      (∀ m, oppositionMode m.appearance = m) ∧
      Fintype.card OppositionMode = 3 ∧
      oppositionMode .bothAvoided = .bothBad ∧
      oppositionMode .neitherOrAlike = .bothNeither ∧
      oppositionMode .oneAvoidedOneChosen = .goodAndBad ∧
      (∀ m : OppositionMode, m.bothAvoided = true ↔ m = .bothBad) ∧
      (∀ m : OppositionMode, m.neitherOrAlike = true ↔ m = .bothNeither) ∧
      (∀ m : OppositionMode, m.trueOfPleasureAndPain = true ↔ m = .goodAndBad) := by
  decide

/-- `ΑἱρέσεωςΛόγος`: ground for choosing an activity (Κ.6 1176b2-7). -/
inductive ChoiceGround where
  /-- `ΔιἝτερα`. -/
  | forOtherEnds
  /-- `ΜηδὲνΠαρὰΤὴνἘνέργειαν`. -/
  | nothingBeyondActivity
  deriving DecidableEq, Fintype

/-- `ἘνεργείαςΑἵρεσις`: necessary/instrumental vs per-se activities in Κ.6 1176b2-7 order. -/
inductive ActivityChoice where
  /-- `ἈναγκαῖαιΚαὶΔιἝτερα`. -/
  | necessaryAndForOtherEnds
  /-- `ΚαθΑὑτὰςΑἱρεταί`. -/
  | chosenPerSe
  deriving DecidableEq, Fintype

/-- Choice ground to activity class (Κ.6 1176b2-7). -/
-- ethica:begin activityChoice
def activityChoice : ChoiceGround → ActivityChoice
  | .forOtherEnds => .necessaryAndForOtherEnds
  | .nothingBeyondActivity => .chosenPerSe
-- ethica:end activityChoice

/-- Inverse map from activity class to choice ground. -/
def ActivityChoice.ground : ActivityChoice → ChoiceGround
  | .necessaryAndForOtherEnds => .forOtherEnds
  | .chosenPerSe => .nothingBeyondActivity

/-- Whether choiceworthy for itself, seeking nothing beyond the activity (Κ.6 1176b2-7). -/
-- ethica:begin activityChoiceChosenPerSe
def ActivityChoice.isChosenPerSe : ActivityChoice → Bool
  | .necessaryAndForOtherEnds => false
  | .chosenPerSe => true
-- ethica:end activityChoiceChosenPerSe

/-- Whether happiness must be placed among these activities (Κ.6 1176b3-6). -/
-- ethica:begin activityChoiceHappinessBelongsHere
def ActivityChoice.happinessBelongsHere : ActivityChoice → Bool
  | .necessaryAndForOtherEnds => false
  | .chosenPerSe => true
-- ethica:end activityChoiceHappinessBelongsHere

/-- Necessary/instrumental and per-se activities biject with `ChoiceGround` via exact cell
mappings, placing happiness among the per-se choiceworthy activities (Κ.6 1176b2-7). -/
theorem activity_choice_division :
    (∀ g, (activityChoice g).ground = g) ∧
      (∀ c, activityChoice c.ground = c) ∧
      Fintype.card ActivityChoice = 2 ∧
      activityChoice .forOtherEnds = .necessaryAndForOtherEnds ∧
      activityChoice .nothingBeyondActivity = .chosenPerSe ∧
      (∀ c : ActivityChoice, c.isChosenPerSe = true ↔ c = .chosenPerSe) ∧
      (∀ c : ActivityChoice, c.happinessBelongsHere = c.isChosenPerSe) := by
  decide

/-- `ΣπουδῆςΚρίσις`: seriousness as end vs resemblance to relaxation (Κ.6 1176b7-1177a11). -/
inductive SeriousnessVerdict where
  /-- `ΜετὰΣπουδῆςΚαὶΤέλος`. -/
  | seriousAndEnd
  /-- `ἈναπαύσειἜοικεν`. -/
  | resemblesRelaxation
  deriving DecidableEq, Fintype

/-- `ΚαθΑὑτὴνἘνέργεια`: virtuous actions vs pleasant amusements in Κ.6 1176b7-1177a11 order. -/
inductive PerSeActivity where
  /-- `ΚατἈρετὴνΠράξεις`. -/
  | virtuousActions
  /-- `ἩδεῖαιΠαιδιαί`. -/
  | pleasantAmusements
  deriving DecidableEq, Fintype

/-- Seriousness verdict to per-se activity (Κ.6 1176b7-1177a11). -/
-- ethica:begin perSeActivity
def perSeActivity : SeriousnessVerdict → PerSeActivity
  | .seriousAndEnd => .virtuousActions
  | .resemblesRelaxation => .pleasantAmusements
-- ethica:end perSeActivity

/-- Inverse map from per-se activity to seriousness verdict. -/
def PerSeActivity.verdict : PerSeActivity → SeriousnessVerdict
  | .virtuousActions => .seriousAndEnd
  | .pleasantAmusements => .resemblesRelaxation

/-- Whether happiness lies in these activities (Κ.6 1176b27-28, 1177a9-11). -/
-- ethica:begin perSeActivityHappinessInThese
def PerSeActivity.happinessInThese : PerSeActivity → Bool
  | .virtuousActions => true
  | .pleasantAmusements => false
-- ethica:end perSeActivityHappinessInThese

/-- Whether accompanied by seriousness (Κ.6 1177a1-4). -/
-- ethica:begin perSeActivityWithSeriousness
def PerSeActivity.withSeriousness : PerSeActivity → Bool
  | .virtuousActions => true
  | .pleasantAmusements => false
-- ethica:end perSeActivityWithSeriousness

/-- Whether resembling relaxation for the sake of activity (Κ.6 1176b33-1177a1). -/
-- ethica:begin perSeActivityResemblesRelaxation
def PerSeActivity.resemblesRelaxation : PerSeActivity → Bool
  | .virtuousActions => false
  | .pleasantAmusements => true
-- ethica:end perSeActivityResemblesRelaxation

/-- Strict ranking: serious virtuous actions are better than amusements (Κ.6 1177a3-6). -/
-- ethica:begin perSeActivityBetter
def PerSeActivity.better : PerSeActivity × PerSeActivity → Bool
  | (.virtuousActions, .virtuousActions) => false
  | (.virtuousActions, .pleasantAmusements) => true
  | (.pleasantAmusements, .virtuousActions) => false
  | (.pleasantAmusements, .pleasantAmusements) => false
-- ethica:end perSeActivityBetter

/-- Virtuous actions and pleasant amusements biject with `SeriousnessVerdict` via exact cell
mappings: happiness lies in serious virtuous actions, amusement resembles relaxation rather than
an end, and virtuous actions are strictly better than amusements (Κ.6 1176b7-1177a11). -/
theorem per_se_activity_division :
    (∀ v, (perSeActivity v).verdict = v) ∧
      (∀ a, perSeActivity a.verdict = a) ∧
      Fintype.card PerSeActivity = 2 ∧
      perSeActivity .seriousAndEnd = .virtuousActions ∧
      perSeActivity .resemblesRelaxation = .pleasantAmusements ∧
      (∀ a : PerSeActivity, a.happinessInThese = true ↔ a = .virtuousActions) ∧
      (∀ a : PerSeActivity, a.withSeriousness = a.happinessInThese) ∧
      (∀ a : PerSeActivity, a.resemblesRelaxation = !a.withSeriousness) ∧
      (∀ a b : PerSeActivity,
        PerSeActivity.better (a, b) = true ↔ a = .virtuousActions ∧ b = .pleasantAmusements) := by
  decide

/-! ## Book I foundations: ends, architectonic sciences, known starting points, and per-se goods (Α.1, Α.4, Α.6) -/

/-- `ΠρὸςΠρᾶξινΣχέσις`: whether an end is the activity itself or a work beyond it (Α.1
1094a3-6). -/
inductive EndRelation where
  /-- `ΑὐτὴἩἘνέργεια`. -/
  | activityItself
  /-- `ΠαρὰΤὴνΠρᾶξινἜργον`. -/
  | workBeyondAction
  deriving DecidableEq, Fintype

/-- `ΤέλουςΤρόπος`: activity vs work beyond action in Α.1 1094a4-5 order. -/
inductive EndMode where
  /-- `Ἐνέργεια`. -/
  | activity
  /-- `ἜργονΠαρὰΤὴνΠρᾶξιν`. -/
  | workBeyondAction
  deriving DecidableEq, Fintype

/-- Relation to action mapped to end mode (Α.1 1094a3-6). -/
-- ethica:begin endMode
def endMode : EndRelation → EndMode
  | .activityItself => .activity
  | .workBeyondAction => .workBeyondAction
-- ethica:end endMode

/-- Inverse map from end mode to relation to action. -/
def EndMode.relation : EndMode → EndRelation
  | .activity => .activityItself
  | .workBeyondAction => .workBeyondAction

/-- Whether the end is a work beyond the action (Α.1 1094a4-5). -/
-- ethica:begin endModeWorkBeyondAction
def EndMode.hasWorkBeyondAction : EndMode → Bool
  | .activity => false
  | .workBeyondAction => true
-- ethica:end endModeWorkBeyondAction

/-- Whether the work is naturally better than the activity (Α.1 1094a5-6). -/
-- ethica:begin endModeWorkNaturallyBetter
def EndMode.workNaturallyBetter : EndMode → Bool
  | .activity => false
  | .workBeyondAction => true
-- ethica:end endModeWorkNaturallyBetter

/-- Activity and product ends biject with `EndRelation` via exact cell mappings, with product
ends uniquely having a work beyond the action that is naturally better than the activity (Α.1
1094a3-6). -/
theorem end_mode_division :
    (∀ r, (endMode r).relation = r) ∧
      (∀ m, endMode m.relation = m) ∧
      Fintype.card EndMode = 2 ∧
      endMode .activityItself = .activity ∧
      endMode .workBeyondAction = .workBeyondAction ∧
      (∀ m : EndMode, m.hasWorkBeyondAction = true ↔ m = .workBeyondAction) ∧
      (∀ m : EndMode, m.workNaturallyBetter = m.hasWorkBeyondAction) := by
  decide

/-- `ΤάξεωςΣχέσις`: governing other sciences vs standing under another (Α.1 1094a9-16). -/
inductive Subordination where
  /-- `ἌλλαςὙφΑὑτὴνἜχει`. -/
  | governsOthers
  /-- `ὙπἌλληνΤέτακται`. -/
  | underAnother
  deriving DecidableEq, Fintype

/-- `ἘπιστήμηςΤάξις`: architectonic vs subordinate science/capacity in Α.1 1094a14-16 order. -/
inductive ScienceRank where
  /-- `Ἀρχιτεκτονική`. -/
  | architectonic
  /-- `ὙπΑὐτήν`. -/
  | subordinate
  deriving DecidableEq, Fintype

/-- Subordination relation to science rank (Α.1 1094a9-16). -/
-- ethica:begin scienceRank
def scienceRank : Subordination → ScienceRank
  | .governsOthers => .architectonic
  | .underAnother => .subordinate
-- ethica:end scienceRank

/-- Inverse map from science rank to subordination relation. -/
def ScienceRank.subordination : ScienceRank → Subordination
  | .architectonic => .governsOthers
  | .subordinate => .underAnother

/-- Whether architectonic (Α.1 1094a14-16). -/
-- ethica:begin scienceRankArchitectonic
def ScienceRank.isArchitectonic : ScienceRank → Bool
  | .architectonic => true
  | .subordinate => false
-- ethica:end scienceRankArchitectonic

/-- Whether pursued for the sake of the architectonic science (Α.1 1094a15-16). -/
-- ethica:begin scienceRankPursuedForArchitectonic
def ScienceRank.pursuedForArchitectonic : ScienceRank → Bool
  | .architectonic => false
  | .subordinate => true
-- ethica:end scienceRankPursuedForArchitectonic

/-- Strict ranking: architectonic ends are more choiceworthy than subordinate ones (Α.1
1094a14-16). -/
-- ethica:begin scienceRankEndMoreChoiceworthy
def ScienceRank.endMoreChoiceworthy : ScienceRank × ScienceRank → Bool
  | (.architectonic, .architectonic) => false
  | (.architectonic, .subordinate) => true
  | (.subordinate, .architectonic) => false
  | (.subordinate, .subordinate) => false
-- ethica:end scienceRankEndMoreChoiceworthy

/-- Architectonic and subordinate sciences biject with `Subordination` via exact cell mappings,
partition governing vs pursued-for-the-other, and strictly rank architectonic ends as more
choiceworthy (Α.1 1094a9-16). -/
theorem science_rank_division :
    (∀ s, (scienceRank s).subordination = s) ∧
      (∀ r, scienceRank r.subordination = r) ∧
      Fintype.card ScienceRank = 2 ∧
      scienceRank .governsOthers = .architectonic ∧
      scienceRank .underAnother = .subordinate ∧
      (∀ r : ScienceRank, r.isArchitectonic = true ↔ r = .architectonic) ∧
      (∀ r : ScienceRank, r.pursuedForArchitectonic = !r.isArchitectonic) ∧
      (∀ a b : ScienceRank,
        ScienceRank.endMoreChoiceworthy (a, b) = true ↔
          a = .architectonic ∧ b = .subordinate) := by
  decide

/-- `ΓνώσεωςΣχέσις`: known to us vs known unqualifiedly (Α.4 1095b2-4). -/
inductive KnownRelation where
  /-- `Ἡμῖν`. -/
  | toUs
  /-- `Ἁπλῶς`. -/
  | unqualified
  deriving DecidableEq, Fintype

/-- `ΓνωρίμουΕἶδος`: known to us vs known unqualifiedly in Α.4 1095b2-3 order. -/
inductive KnownKind where
  /-- `ἩμῖνΓνώριμον`. -/
  | knownToUs
  /-- `ἉπλῶςΓνώριμον`. -/
  | knownUnqualifiedly
  deriving DecidableEq, Fintype

/-- Relation to knowledge mapped to known kind (Α.4 1095b2-4). -/
-- ethica:begin knownKind
def knownKind : KnownRelation → KnownKind
  | .toUs => .knownToUs
  | .unqualified => .knownUnqualifiedly
-- ethica:end knownKind

/-- Inverse map from known kind to relation. -/
def KnownKind.relation : KnownKind → KnownRelation
  | .knownToUs => .toUs
  | .knownUnqualifiedly => .unqualified

/-- Whether inquiry for us should start from these (Α.4 1095b3-4). -/
-- ethica:begin knownKindStartHere
def KnownKind.startHere : KnownKind → Bool
  | .knownToUs => true
  | .knownUnqualifiedly => false
-- ethica:end knownKindStartHere

/-- Whether known unqualifiedly (Α.4 1095b2-3). -/
-- ethica:begin knownKindUnqualified
def KnownKind.isUnqualified : KnownKind → Bool
  | .knownToUs => false
  | .knownUnqualifiedly => true
-- ethica:end knownKindUnqualified

/-- Known-to-us and known-unqualifiedly biject with `KnownRelation` via exact cell mappings and
oppose the human starting point against what is known unqualifiedly (Α.4 1095a30-b4). -/
theorem known_kind_division :
    (∀ r, (knownKind r).relation = r) ∧
      (∀ k, knownKind k.relation = k) ∧
      Fintype.card KnownKind = 2 ∧
      knownKind .toUs = .knownToUs ∧
      knownKind .unqualified = .knownUnqualifiedly ∧
      (∀ k : KnownKind, k.startHere = true ↔ k = .knownToUs) ∧
      (∀ k : KnownKind, k.isUnqualified = !k.startHere) := by
  decide

/-- `ΔιώξεωςΤρόπος`: pursued per se vs productive/preservative/preventive (Α.6 1096b10-19). -/
inductive PursuitMode where
  /-- `ΚαθΑὑτὰΔιωκόμενα`. -/
  | pursuedPerSe
  /-- `ΠοιητικὰἪΦυλακτικὰἪΚωλυτικά`. -/
  | productivePreservativeOrPreventive
  deriving DecidableEq, Fintype

/-- `ἈγαθοῦΛέξις`: goods called good per se vs on account of per-se goods in Α.6 1096b10-14
order. -/
inductive GoodSense where
  /-- `ΚαθΑὑτά`. -/
  | perSe
  /-- `ΔιὰΤαῦτα`. -/
  | onAccountOfThese
  deriving DecidableEq, Fintype

/-- Pursuit mode to sense of good (Α.6 1096b8-19). -/
-- ethica:begin goodSense
def goodSense : PursuitMode → GoodSense
  | .pursuedPerSe => .perSe
  | .productivePreservativeOrPreventive => .onAccountOfThese
-- ethica:end goodSense

/-- Inverse map from sense of good to pursuit mode. -/
def GoodSense.mode : GoodSense → PursuitMode
  | .perSe => .pursuedPerSe
  | .onAccountOfThese => .productivePreservativeOrPreventive

/-- Whether pursued even when isolated alone (Α.6 1096b16-17). -/
-- ethica:begin goodSensePursuedEvenAlone
def GoodSense.pursuedEvenAlone : GoodSense → Bool
  | .perSe => true
  | .onAccountOfThese => false
-- ethica:end goodSensePursuedEvenAlone

/-- Whether called good on account of the per-se goods (Α.6 1096b10-14). -/
-- ethica:begin goodSenseCalledForPerSe
def GoodSense.calledForPerSe : GoodSense → Bool
  | .perSe => false
  | .onAccountOfThese => true
-- ethica:end goodSenseCalledForPerSe

/-- Per-se and instrumental senses of good biject with `PursuitMode` via exact cell mappings and
partition goods pursued even alone from those called good on their account (Α.6 1096b8-19). -/
theorem good_sense_division :
    (∀ m, (goodSense m).mode = m) ∧
      (∀ s, goodSense s.mode = s) ∧
      Fintype.card GoodSense = 2 ∧
      goodSense .pursuedPerSe = .perSe ∧
      goodSense .productivePreservativeOrPreventive = .onAccountOfThese ∧
      (∀ s : GoodSense, s.pursuedEvenAlone = true ↔ s = .perSe) ∧
      (∀ s : GoodSense, s.calledForPerSe = !s.pursuedEvenAlone) := by
  decide

/-! ## Objects of choice, object of wish, and intemperance vs cowardice (Β.3, Γ.4, Γ.12) -/

/-- `ΦυγῆςἘναντίον`: the three objects of avoidance contrary to the three objects of choice (Β.3
1104b30-32). -/
inductive AvoidanceContrary where
  /-- `Αἰσχρόν`. -/
  | base
  /-- `Βλαβερόν`. -/
  | harmful
  /-- `Λυπηρόν`. -/
  | painful
  deriving DecidableEq, Fintype

/-- `ΑἱρέσεωςΕἶδος`: the three objects of choice in Β.3 1104b30-31 order. -/
inductive ChoiceObject where
  /-- `Καλόν`. -/
  | noble
  /-- `Συμφέρον`. -/
  | advantageous
  /-- `Ἡδύ`. -/
  | pleasant
  deriving DecidableEq, Fintype

/-- Avoidance contrary to object of choice (Β.3 1104b30-32). -/
-- ethica:begin choiceObject
def choiceObject : AvoidanceContrary → ChoiceObject
  | .base => .noble
  | .harmful => .advantageous
  | .painful => .pleasant
-- ethica:end choiceObject

/-- Contrary object of avoidance (Β.3 1104b30-32). -/
-- ethica:begin choiceObjectContrary
def ChoiceObject.contrary : ChoiceObject → AvoidanceContrary
  | .noble => .base
  | .advantageous => .harmful
  | .pleasant => .painful
-- ethica:end choiceObjectContrary

/-- Whether Β.3 1104b34-35 states this object is shared with animals (`some true` for pleasure,
`none` for the unstated cases). -/
-- ethica:begin choiceObjectSharedWithAnimals
def ChoiceObject.sharedWithAnimals : ChoiceObject → Option Bool
  | .noble => none
  | .advantageous => none
  | .pleasant => some true
-- ethica:end choiceObjectSharedWithAnimals

/-- Whether Β.3 1104b35-1105a1 states this object accompanies every object of choice (`some true`
for pleasure, `none` for the unstated cases). -/
-- ethica:begin choiceObjectAccompaniesAll
def ChoiceObject.accompaniesAll : ChoiceObject → Option Bool
  | .noble => none
  | .advantageous => none
  | .pleasant => some true
-- ethica:end choiceObjectAccompaniesAll

/-- The three objects of choice biject with `AvoidanceContrary` via exact cell mappings, recording
`some true` for pleasure and `none` for the unstated cases on animal-sharing and accompanying all
objects of choice (Β.3 1104b30-1105a1). -/
theorem choice_object_division :
    (∀ a, (choiceObject a).contrary = a) ∧
      (∀ c, choiceObject c.contrary = c) ∧
      Fintype.card ChoiceObject = 3 ∧
      choiceObject .base = .noble ∧
      choiceObject .harmful = .advantageous ∧
      choiceObject .painful = .pleasant ∧
      ChoiceObject.noble.sharedWithAnimals = none ∧
      ChoiceObject.advantageous.sharedWithAnimals = none ∧
      ChoiceObject.pleasant.sharedWithAnimals = some true ∧
      ChoiceObject.noble.accompaniesAll = none ∧
      ChoiceObject.advantageous.accompaniesAll = none ∧
      ChoiceObject.pleasant.accompaniesAll = some true := by
  decide

/-- `ΒουλήσεωςὍρος`: unqualifiedly and in truth vs what appears to each (Γ.4 1113a23-b2). -/
inductive WishStandard where
  /-- `ἉπλῶςΚαὶΚατἈλήθειαν`. -/
  | unqualifiedTruth
  /-- `ἙκάστῳΤὸΦαινόμενον`. -/
  | apparentToEach
  deriving DecidableEq, Fintype

/-- `ΒουλητοῦΕἶδος`: the good vs the apparent good in Γ.4 1113a23-24 order. -/
inductive WishObject where
  /-- `Τἀγαθόν`. -/
  | theGood
  /-- `ΦαινόμενονἈγαθόν`. -/
  | apparentGood
  deriving DecidableEq, Fintype

/-- Standard of wish to object of wish (Γ.4 1113a15-b2). -/
-- ethica:begin wishObject
def wishObject : WishStandard → WishObject
  | .unqualifiedTruth => .theGood
  | .apparentToEach => .apparentGood
-- ethica:end wishObject

/-- Inverse map from object of wish to standard. -/
def WishObject.standard : WishObject → WishStandard
  | .theGood => .unqualifiedTruth
  | .apparentGood => .apparentToEach

/-- Whether wished unqualifiedly and in truth (Γ.4 1113a23-25). -/
-- ethica:begin wishObjectUnqualifiedTruth
def WishObject.unqualifiedTruth : WishObject → Bool
  | .theGood => true
  | .apparentGood => false
-- ethica:end wishObjectUnqualifiedTruth

/-- Whether what appears good to each person (Γ.4 1113a24-26). -/
-- ethica:begin wishObjectApparentToEach
def WishObject.apparentToEach : WishObject → Bool
  | .theGood => false
  | .apparentGood => true
-- ethica:end wishObjectApparentToEach

/-- The true good and apparent good of wish biject with `WishStandard` via exact cell mappings
and oppose unqualified truth against what appears to each (Γ.4 1113a15-b2). -/
theorem wish_object_division :
    (∀ s, (wishObject s).standard = s) ∧
      (∀ w, wishObject w.standard = w) ∧
      Fintype.card WishObject = 2 ∧
      wishObject .unqualifiedTruth = .theGood ∧
      wishObject .apparentToEach = .apparentGood ∧
      (∀ w : WishObject, w.unqualifiedTruth = true ↔ w = .theGood) ∧
      (∀ w : WishObject, w.apparentToEach = !w.unqualifiedTruth) := by
  decide

/-- `ΠάθουςΚίνησις`: through pleasure vs through pain (Γ.12 1119a21-24). -/
inductive PassionMotive where
  /-- `ΔιἩδονήν`. -/
  | throughPleasure
  /-- `ΔιὰΛύπην`. -/
  | throughPain
  deriving DecidableEq, Fintype

/-- `ἈκολασίαΚαὶΔειλία`: intemperance vs cowardice in Γ.12 1119a21-22 order. -/
inductive IntemperanceOrCowardice where
  /-- `Ἀκολασία`. -/
  | intemperance
  /-- `Δειλία`. -/
  | cowardice
  deriving DecidableEq, Fintype

/-- Passion motive to vice in the Γ.12 comparison (Γ.12 1119a21-33). -/
-- ethica:begin intemperanceOrCowardice
def intemperanceOrCowardice : PassionMotive → IntemperanceOrCowardice
  | .throughPleasure => .intemperance
  | .throughPain => .cowardice
-- ethica:end intemperanceOrCowardice

/-- Inverse map from vice to passion motive. -/
def IntemperanceOrCowardice.motive : IntemperanceOrCowardice → PassionMotive
  | .intemperance => .throughPleasure
  | .cowardice => .throughPain

/-- Strict ranking: intemperance resembles the voluntary more than cowardice (Γ.12 1119a21-25). -/
-- ethica:begin intemperanceOrCowardiceMoreLikeVoluntary
def IntemperanceOrCowardice.moreLikeVoluntary : IntemperanceOrCowardice × IntemperanceOrCowardice → Bool
  | (.intemperance, .intemperance) => false
  | (.intemperance, .cowardice) => true
  | (.cowardice, .intemperance) => false
  | (.cowardice, .cowardice) => false
-- ethica:end intemperanceOrCowardiceMoreLikeVoluntary

/-- Whether pain distorts and destroys the subject's nature (Γ.12 1119a23-24). -/
-- ethica:begin intemperanceOrCowardiceDistortsNature
def IntemperanceOrCowardice.distortsNature : IntemperanceOrCowardice → Bool
  | .intemperance => false
  | .cowardice => true
-- ethica:end intemperanceOrCowardiceDistortsNature

/-- Whether particular acts are more voluntary than the whole state (Γ.12 1119a27-33). -/
-- ethica:begin intemperanceOrCowardiceParticularsMoreVoluntary
def IntemperanceOrCowardice.particularsMoreVoluntary : IntemperanceOrCowardice → Bool
  | .intemperance => true
  | .cowardice => false
-- ethica:end intemperanceOrCowardiceParticularsMoreVoluntary

/-- Whether the whole state is more voluntary than particular acts (Γ.12 1119a27-33). -/
-- ethica:begin intemperanceOrCowardiceWholeMoreVoluntary
def IntemperanceOrCowardice.wholeMoreVoluntary : IntemperanceOrCowardice → Bool
  | .intemperance => false
  | .cowardice => true
-- ethica:end intemperanceOrCowardiceWholeMoreVoluntary

/-- Intemperance and cowardice biject with `PassionMotive` via exact cell mappings, strictly rank
intemperance as more like the voluntary, mark cowardice's pain as nature-distorting, and reverse
particular vs whole-state voluntariness (Γ.12 1119a21-33). -/
theorem intemperance_or_cowardice_division :
    (∀ m, (intemperanceOrCowardice m).motive = m) ∧
      (∀ v, intemperanceOrCowardice v.motive = v) ∧
      Fintype.card IntemperanceOrCowardice = 2 ∧
      intemperanceOrCowardice .throughPleasure = .intemperance ∧
      intemperanceOrCowardice .throughPain = .cowardice ∧
      (∀ v : IntemperanceOrCowardice, v.distortsNature = true ↔ v = .cowardice) ∧
      (∀ v : IntemperanceOrCowardice,
        v.particularsMoreVoluntary = true ↔ v = .intemperance) ∧
      (∀ v : IntemperanceOrCowardice, v.wholeMoreVoluntary = !v.particularsMoreVoluntary) ∧
      (∀ a b : IntemperanceOrCowardice,
        IntemperanceOrCowardice.moreLikeVoluntary (a, b) = true ↔
          a = .intemperance ∧ b = .cowardice) := by
  decide

/-! ## Good deliberation, knowledge in acrasia, and VII.11 objections against pleasure (Ζ.9, Η.3, Η.11) -/

/-- `ΖητήσεωςΤρόπος`: mode of inquiry distinguishing good deliberation from science, good
guesswork, and opinion (Ζ.9 1142a32-b16). -/
inductive InquiryMode where
  /-- `ΟὐΖητεῖἬδηΕἰδώς`. -/
  | noInquiryAlreadyKnows
  /-- `ἌνευΛόγουΚαὶΤαχύ`. -/
  | withoutReasonAndQuick
  /-- `ἬδηὭρισταιΦάσις`. -/
  | alreadySettledAssertion
  /-- `ὈρθότηςΖητούσηςΔιανοίας`. -/
  | rightnessOfInquiringThought
  deriving DecidableEq, Fintype

/-- `ΕὐβουλίαςΔιάκρισις`: science, good guesswork, opinion, and good deliberation in Ζ.9
1142a32-b16 order. -/
inductive EubouliaContrast where
  /-- `Ἐπιστήμη`. -/
  | science
  /-- `Εὐστοχία`. -/
  | goodGuesswork
  /-- `Δόξα`. -/
  | opinion
  /-- `Εὐβουλία`. -/
  | goodDeliberation
  deriving DecidableEq, Fintype

/-- Inquiry mode to Ζ.9 contrast item (Ζ.9 1142a32-b16). -/
-- ethica:begin eubouliaContrast
def eubouliaContrast : InquiryMode → EubouliaContrast
  | .noInquiryAlreadyKnows => .science
  | .withoutReasonAndQuick => .goodGuesswork
  | .alreadySettledAssertion => .opinion
  | .rightnessOfInquiringThought => .goodDeliberation
-- ethica:end eubouliaContrast

/-- Inverse map from Ζ.9 contrast item to inquiry mode. -/
def EubouliaContrast.inquiryMode : EubouliaContrast → InquiryMode
  | .science => .noInquiryAlreadyKnows
  | .goodGuesswork => .withoutReasonAndQuick
  | .opinion => .alreadySettledAssertion
  | .goodDeliberation => .rightnessOfInquiringThought

/-- Whether inquiring and calculating (Ζ.9 1142a34-b15). -/
-- ethica:begin eubouliaContrastInquiresAndCalculates
def EubouliaContrast.inquiresAndCalculates : EubouliaContrast → Bool
  | .science => false
  | .goodGuesswork => false
  | .opinion => false
  | .goodDeliberation => true
-- ethica:end eubouliaContrastInquiresAndCalculates

/-- Whether Ζ.9 1142b2-12 pronounces this without reason and quick (`some true` for good
guesswork, `some false` for good deliberation, `none` for science and opinion). -/
-- ethica:begin eubouliaContrastWithoutReasonAndQuick
def EubouliaContrast.withoutReasonAndQuick : EubouliaContrast → Option Bool
  | .science => none
  | .goodGuesswork => some true
  | .opinion => none
  | .goodDeliberation => some false
-- ethica:end eubouliaContrastWithoutReasonAndQuick

/-- Whether Ζ.9 1142b12-14 pronounces this already an assertion (`some true` for opinion,
`some false` for good deliberation, `none` for science and good guesswork). -/
-- ethica:begin eubouliaContrastAlreadyAssertion
def EubouliaContrast.alreadyAssertion : EubouliaContrast → Option Bool
  | .science => none
  | .goodGuesswork => none
  | .opinion => some true
  | .goodDeliberation => some false
-- ethica:end eubouliaContrastAlreadyAssertion

/-- Science, good guesswork, opinion, and good deliberation biject with `InquiryMode` via exact
cell mappings, isolating good deliberation as inquiring and calculating while keeping unstated
pronouncements as `none` (Ζ.9 1142a32-b16). -/
theorem euboulia_contrast_division :
    (∀ m, (eubouliaContrast m).inquiryMode = m) ∧
      (∀ c, eubouliaContrast c.inquiryMode = c) ∧
      Fintype.card EubouliaContrast = 4 ∧
      eubouliaContrast .noInquiryAlreadyKnows = .science ∧
      eubouliaContrast .withoutReasonAndQuick = .goodGuesswork ∧
      eubouliaContrast .alreadySettledAssertion = .opinion ∧
      eubouliaContrast .rightnessOfInquiringThought = .goodDeliberation ∧
      (∀ c : EubouliaContrast, c.inquiresAndCalculates = true ↔ c = .goodDeliberation) ∧
      EubouliaContrast.science.withoutReasonAndQuick = none ∧
      EubouliaContrast.goodGuesswork.withoutReasonAndQuick = some true ∧
      EubouliaContrast.opinion.withoutReasonAndQuick = none ∧
      EubouliaContrast.goodDeliberation.withoutReasonAndQuick = some false ∧
      EubouliaContrast.science.alreadyAssertion = none ∧
      EubouliaContrast.goodGuesswork.alreadyAssertion = none ∧
      EubouliaContrast.opinion.alreadyAssertion = some true ∧
      EubouliaContrast.goodDeliberation.alreadyAssertion = some false := by
  decide

/-- `ΕὐβουλίαςΤέλος`: unqualified end vs particular end (Ζ.9 1142b28-31). -/
inductive EubouliaEnd where
  /-- `ΠρὸςΤὸΤέλοςΤὸἉπλῶς`. -/
  | unqualifiedEnd
  /-- `ΠρόςΤιΤέλος`. -/
  | particularEnd
  deriving DecidableEq, Fintype

/-- `ΕὐβουλίαςΕἶδος`: unqualified vs particular good deliberation in Ζ.9 1142b28-31 order. -/
inductive EubouliaKind where
  /-- `Ἁπλῶς`. -/
  | unqualified
  /-- `Τίς`. -/
  | particular
  deriving DecidableEq, Fintype

/-- End of good deliberation to kind (Ζ.9 1142b28-33). -/
-- ethica:begin eubouliaKind
def eubouliaKind : EubouliaEnd → EubouliaKind
  | .unqualifiedEnd => .unqualified
  | .particularEnd => .particular
-- ethica:end eubouliaKind

/-- Inverse map from kind of good deliberation to end. -/
def EubouliaKind.endKind : EubouliaKind → EubouliaEnd
  | .unqualified => .unqualifiedEnd
  | .particular => .particularEnd

/-- Whether succeeding toward the unqualified end (Ζ.9 1142b29-30). -/
-- ethica:begin eubouliaKindTowardUnqualifiedEnd
def EubouliaKind.towardUnqualifiedEnd : EubouliaKind → Bool
  | .unqualified => true
  | .particular => false
-- ethica:end eubouliaKindTowardUnqualifiedEnd

/-- Whether succeeding toward a particular end (Ζ.9 1142b30-31). -/
-- ethica:begin eubouliaKindTowardParticularEnd
def EubouliaKind.towardParticularEnd : EubouliaKind → Bool
  | .unqualified => false
  | .particular => true
-- ethica:end eubouliaKindTowardParticularEnd

/-- Unqualified and particular good deliberation biject with `EubouliaEnd` via exact cell
mappings and partition the unqualified end against a particular end (Ζ.9 1142b28-33). -/
theorem euboulia_kind_division :
    (∀ e, (eubouliaKind e).endKind = e) ∧
      (∀ k, eubouliaKind k.endKind = k) ∧
      Fintype.card EubouliaKind = 2 ∧
      eubouliaKind .unqualifiedEnd = .unqualified ∧
      eubouliaKind .particularEnd = .particular ∧
      (∀ k : EubouliaKind, k.towardUnqualifiedEnd = true ↔ k = .unqualified) ∧
      (∀ k : EubouliaKind, k.towardParticularEnd = !k.towardUnqualifiedEnd) := by
  decide

/-- `ΜὴΧρωμένουἝξις`: state of having knowledge without using it (Η.3 1146b31-35, 1147a10-18). -/
inductive UnusedKnowledgeState where
  /-- `ἉπλῶςΜὴΘεωρῶν`. -/
  | simplyNotContemplating
  /-- `ἜχωνΠωςΚαὶΜὴἜχων`. -/
  | havingInAWayAndNotHaving
  deriving DecidableEq, Fintype

/-- `ἘπιστήμηςΧρῆσις`: having without using vs having and contemplating (Η.3 1146b31-1147a18). -/
inductive KnowledgeUse where
  /-- `ἜχωνΟὐΧρώμενος`. -/
  | havingNotUsing (state : UnusedKnowledgeState)
  /-- `ἜχωνΚαὶΘεωρῶν`. -/
  | havingAndContemplating
  deriving DecidableEq, Fintype

/-- `ἘπιστήμηςΤρόπος`: modes of knowing in Η.3 1146b31-1147a24 order. -/
inductive KnowledgeMode where
  /-- `ἜχωνΟὐΘεωρῶν`. -/
  | havingNotContemplating
  /-- `ἜχωνΚαὶΘεωρῶν`. -/
  | havingAndContemplating
  /-- `ἜχωνΠωςΚαὶΜὴἜχων`. -/
  | havingInAWayAndNotHaving
  deriving DecidableEq, Fintype

/-- Knowledge use to mode of knowing (Η.3 1146b31-1147a24). -/
-- ethica:begin knowledgeMode
def knowledgeMode : KnowledgeUse → KnowledgeMode
  | .havingNotUsing .simplyNotContemplating => .havingNotContemplating
  | .havingAndContemplating => .havingAndContemplating
  | .havingNotUsing .havingInAWayAndNotHaving => .havingInAWayAndNotHaving
-- ethica:end knowledgeMode

/-- Inverse map from mode of knowing to knowledge use. -/
def KnowledgeMode.use : KnowledgeMode → KnowledgeUse
  | .havingNotContemplating => .havingNotUsing .simplyNotContemplating
  | .havingAndContemplating => .havingAndContemplating
  | .havingInAWayAndNotHaving => .havingNotUsing .havingInAWayAndNotHaving

/-- Whether actively using and contemplating knowledge (Η.3 1146b31-35, 1147a11-12). -/
-- ethica:begin knowledgeModeUsesAndContemplates
def KnowledgeMode.usesAndContemplates : KnowledgeMode → Bool
  | .havingNotContemplating => false
  | .havingAndContemplating => true
  | .havingInAWayAndNotHaving => false
-- ethica:end knowledgeModeUsesAndContemplates

/-- Whether acting against this mode seems shocking (Η.3 1146b33-35). -/
-- ethica:begin knowledgeModeShockingToActAgainst
def KnowledgeMode.shockingToActAgainst : KnowledgeMode → Bool
  | .havingNotContemplating => false
  | .havingAndContemplating => true
  | .havingInAWayAndNotHaving => false
-- ethica:end knowledgeModeShockingToActAgainst

/-- Whether matching those in passions and the acratic (Η.3 1147a12-18). -/
-- ethica:begin knowledgeModeAsInPassions
def KnowledgeMode.asInPassions : KnowledgeMode → Bool
  | .havingNotContemplating => false
  | .havingAndContemplating => false
  | .havingInAWayAndNotHaving => true
-- ethica:end knowledgeModeAsInPassions

/-- The three Η.3 modes of knowing biject with `KnowledgeUse` via exact cell mappings, isolating
active contemplation as shocking to act against and the passion-bound state as matching the
acratic (Η.3 1146b31-1147a24). -/
theorem knowledge_mode_division :
    (∀ u, (knowledgeMode u).use = u) ∧
      (∀ m, knowledgeMode m.use = m) ∧
      Fintype.card KnowledgeMode = 3 ∧
      knowledgeMode (.havingNotUsing .simplyNotContemplating) = .havingNotContemplating ∧
      knowledgeMode .havingAndContemplating = .havingAndContemplating ∧
      knowledgeMode (.havingNotUsing .havingInAWayAndNotHaving) = .havingInAWayAndNotHaving ∧
      (∀ m : KnowledgeMode, m.usesAndContemplates = true ↔ m = .havingAndContemplating) ∧
      (∀ m : KnowledgeMode, m.shockingToActAgainst = m.usesAndContemplates) ∧
      (∀ m : KnowledgeMode, m.asInPassions = true ↔ m = .havingInAWayAndNotHaving) := by
  decide

/-- `ἩδονῆςἈγαθότης`: stance on pleasure's goodness in the three Η.11 objections (Η.11
1152b8-12). -/
inductive PleasureGoodnessStance where
  /-- `ΟὐδεμίαἈγαθόν`. -/
  | noneIsGood
  /-- `ἜνιαιἈγαθαὶΠολλαὶΦαῦλαι`. -/
  | someGoodMostBad
  /-- `ΠᾶσαιἈγαθὸνΟὐΤἄριστον`. -/
  | allGoodNotTheBest
  deriving DecidableEq, Fintype

/-- `ΠερὶἩδονῆςἜνστασις`: the three anti-hedonist objections in Η.11 1152b8-12 order. -/
inductive PleasureObjection where
  /-- `ΟὐδεμίαἈγαθόν`. -/
  | noneIsGood
  /-- `ἜνιαιΜὲνΑἱΔὲΠολλαὶΦαῦλαι`. -/
  | someGoodMostBad
  /-- `ΟὐΤἄριστονΚἂνΠᾶσαιἈγαθόν`. -/
  | notBestEvenIfAllGood
  deriving DecidableEq, Fintype

/-- Stance on pleasure's goodness to Η.11 objection (Η.11 1152b8-12). -/
-- ethica:begin pleasureObjection
def pleasureObjection : PleasureGoodnessStance → PleasureObjection
  | .noneIsGood => .noneIsGood
  | .someGoodMostBad => .someGoodMostBad
  | .allGoodNotTheBest => .notBestEvenIfAllGood
-- ethica:end pleasureObjection

/-- Inverse map from Η.11 objection to goodness stance. -/
def PleasureObjection.stance : PleasureObjection → PleasureGoodnessStance
  | .noneIsGood => .noneIsGood
  | .someGoodMostBad => .someGoodMostBad
  | .notBestEvenIfAllGood => .allGoodNotTheBest

/-- Whether claiming no pleasure is a good (Η.11 1152b8-10). -/
-- ethica:begin pleasureObjectionSaysNoneGood
def PleasureObjection.saysNoneGood : PleasureObjection → Bool
  | .noneIsGood => true
  | .someGoodMostBad => false
  | .notBestEvenIfAllGood => false
-- ethica:end pleasureObjectionSaysNoneGood

/-- Whether claiming some pleasures are good but most are bad (Η.11 1152b10). -/
-- ethica:begin pleasureObjectionSaysSomeGoodMostBad
def PleasureObjection.saysSomeGoodMostBad : PleasureObjection → Bool
  | .noneIsGood => false
  | .someGoodMostBad => true
  | .notBestEvenIfAllGood => false
-- ethica:end pleasureObjectionSaysSomeGoodMostBad

/-- Whether granting that even if all pleasures are good, pleasure is not the best (Η.11
1152b11-12). -/
-- ethica:begin pleasureObjectionGrantsEvenAllGood
def PleasureObjection.grantsEvenAllGood : PleasureObjection → Bool
  | .noneIsGood => false
  | .someGoodMostBad => false
  | .notBestEvenIfAllGood => true
-- ethica:end pleasureObjectionGrantsEvenAllGood

/-- Whether the Η.11 1152b8-12 objection denies that pleasure is the best good (`some true` for
the first and third; `none` for the second, since Η.11 1152b10 does not exclude a pleasure being
the best, cf. Η.13 1153b7-14). -/
-- ethica:begin pleasureObjectionDeniesPleasureIsBest
def PleasureObjection.deniesPleasureIsBest : PleasureObjection → Option Bool
  | .noneIsGood => some true
  | .someGoodMostBad => none
  | .notBestEvenIfAllGood => some true
-- ethica:end pleasureObjectionDeniesPleasureIsBest

/-- The three Η.11 objections against pleasure biject with `PleasureGoodnessStance` via exact
cell mappings, are uniquely separated by their three claims, and deny that pleasure is the best
good on the first and third positions while leaving it unspecified on the second (Η.11 1152b8-12;
cf. Η.13 1153b7-14). -/
theorem pleasure_objection_division :
    (∀ s, (pleasureObjection s).stance = s) ∧
      (∀ o, pleasureObjection o.stance = o) ∧
      Fintype.card PleasureObjection = 3 ∧
      pleasureObjection .noneIsGood = .noneIsGood ∧
      pleasureObjection .someGoodMostBad = .someGoodMostBad ∧
      pleasureObjection .allGoodNotTheBest = .notBestEvenIfAllGood ∧
      (∀ o : PleasureObjection, o.saysNoneGood = true ↔ o = .noneIsGood) ∧
      (∀ o : PleasureObjection, o.saysSomeGoodMostBad = true ↔ o = .someGoodMostBad) ∧
      (∀ o : PleasureObjection, o.grantsEvenAllGood = true ↔ o = .notBestEvenIfAllGood) ∧
      (∀ o : PleasureObjection,
        o.deniesPleasureIsBest = some true ↔
          (o = .noneIsGood ∨ o = .notBestEvenIfAllGood)) ∧
      PleasureObjection.someGoodMostBad.deniesPleasureIsBest = none := by
  decide

/-! ### Suffering vs doing injustice (Ε.11 1138a28-b5) -/

/-- Relation to the mean in suffering or doing injustice (Ε.11 1138a29-30). -/
inductive RelationToMean where
  | lessThanMean
  | moreThanMean
  deriving DecidableEq, Fintype

/-- Suffering injustice vs doing injustice in Ε.11 1138a28-30 order. -/
inductive SufferingOrDoingInjustice where
  | sufferingInjustice
  | doingInjustice
  deriving DecidableEq, Fintype

def SufferingOrDoingInjustice.relationToMean : SufferingOrDoingInjustice → RelationToMean
  | .sufferingInjustice => .lessThanMean
  | .doingInjustice => .moreThanMean

/-- The Ε.11 1138a28-b5 division of suffering vs doing injustice by relation to the mean. -/
-- ethica:begin sufferingOrDoingInjustice
def sufferingOrDoingInjustice : RelationToMean → SufferingOrDoingInjustice
  | .lessThanMean => .sufferingInjustice
  | .moreThanMean => .doingInjustice
-- ethica:end sufferingOrDoingInjustice

/-- Whether bad: both suffering and doing injustice (Ε.11 1138a28-29). -/
-- ethica:begin sufferingOrDoingInjusticeBad
def SufferingOrDoingInjustice.bad : SufferingOrDoingInjustice → Bool
  | .sufferingInjustice => true
  | .doingInjustice => true
-- ethica:end sufferingOrDoingInjusticeBad

/-- Whether accompanied by vice and blameworthy (Ε.11 1138a31-34). -/
-- ethica:begin sufferingOrDoingInjusticeWithViceAndBlameworthy
def SufferingOrDoingInjustice.withViceAndBlameworthy : SufferingOrDoingInjustice → Bool
  | .sufferingInjustice => false
  | .doingInjustice => true
-- ethica:end sufferingOrDoingInjusticeWithViceAndBlameworthy

/-- Whether without vice and injustice (Ε.11 1138a34-35). -/
-- ethica:begin sufferingOrDoingInjusticeWithoutViceAndInjustice
def SufferingOrDoingInjustice.withoutViceAndInjustice : SufferingOrDoingInjustice → Bool
  | .sufferingInjustice => true
  | .doingInjustice => false
-- ethica:end sufferingOrDoingInjusticeWithoutViceAndInjustice

/-- Whether `a` is worse per se than `b` (Ε.11 1138a31, 1138a35-b2). -/
-- ethica:begin sufferingOrDoingInjusticeWorsePerSe
def SufferingOrDoingInjustice.worsePerSe : SufferingOrDoingInjustice → SufferingOrDoingInjustice → Bool
  | .sufferingInjustice, .sufferingInjustice => false
  | .sufferingInjustice, .doingInjustice => false
  | .doingInjustice, .sufferingInjustice => true
  | .doingInjustice, .doingInjustice => false
-- ethica:end sufferingOrDoingInjusticeWorsePerSe

/-- Suffering and doing injustice biject with `RelationToMean`, are both bad, split cleanly on
vice/blame vs absence of vice/injustice, and strictly rank doing injustice as worse per se
(Ε.11 1138a28-b5). -/
theorem suffering_or_doing_injustice_division :
    (∀ r, (sufferingOrDoingInjustice r).relationToMean = r) ∧
      (∀ s, sufferingOrDoingInjustice s.relationToMean = s) ∧
      Fintype.card SufferingOrDoingInjustice = 2 ∧
      sufferingOrDoingInjustice .lessThanMean = .sufferingInjustice ∧
      sufferingOrDoingInjustice .moreThanMean = .doingInjustice ∧
      (∀ s : SufferingOrDoingInjustice, s.bad = true) ∧
      (∀ s : SufferingOrDoingInjustice, s.withViceAndBlameworthy = true ↔ s = .doingInjustice) ∧
      (∀ s : SufferingOrDoingInjustice,
        s.withoutViceAndInjustice = true ↔ s = .sufferingInjustice) ∧
      (∀ s : SufferingOrDoingInjustice, s.worsePerSe s = false) ∧
      (∀ a b : SufferingOrDoingInjustice,
        a.worsePerSe b = true → b.worsePerSe a = false) ∧
      SufferingOrDoingInjustice.doingInjustice.worsePerSe .sufferingInjustice = true := by
  decide

/-! ### Parties in an unequal friendship (Θ.14 1163b1-18) -/

/-- Greater share allotted to each party in an unequal friendship (Θ.14 1163b1-5). -/
inductive UnequalShare where
  | moreHonour
  | moreGain
  deriving DecidableEq, Fintype

/-- The two parties in an unequal friendship in Θ.14 1163b1-5 order. -/
inductive UnequalFriendshipParty where
  | superior
  | needy
  deriving DecidableEq, Fintype

def UnequalFriendshipParty.share : UnequalFriendshipParty → UnequalShare
  | .superior => .moreHonour
  | .needy => .moreGain

/-- The Θ.14 1163b1-18 division of parties in an unequal friendship by greater share. -/
-- ethica:begin unequalFriendshipParty
def unequalFriendshipParty : UnequalShare → UnequalFriendshipParty
  | .moreHonour => .superior
  | .moreGain => .needy
-- ethica:end unequalFriendshipParty

/-- Whether allotted the greater share of honour (Θ.14 1163b1-5). -/
-- ethica:begin unequalFriendshipPartyAllottedMoreHonour
def UnequalFriendshipParty.allottedMoreHonour : UnequalFriendshipParty → Bool
  | .superior => true
  | .needy => false
-- ethica:end unequalFriendshipPartyAllottedMoreHonour

/-- Whether allotted the greater share of gain (Θ.14 1163b1-5). -/
-- ethica:begin unequalFriendshipPartyAllottedMoreGain
def UnequalFriendshipParty.allottedMoreGain : UnequalFriendshipParty → Bool
  | .superior => false
  | .needy => true
-- ethica:end unequalFriendshipPartyAllottedMoreGain

/-- Whether obligated to render honour in return according to capacity (Θ.14 1163b12-16). -/
-- ethica:begin unequalFriendshipPartyMustRenderHonour
def UnequalFriendshipParty.mustRenderHonour : UnequalFriendshipParty → Bool
  | .superior => false
  | .needy => true
-- ethica:end unequalFriendshipPartyMustRenderHonour

/-- The two parties in an unequal friendship biject with `UnequalShare`, dividing greater honour
for the superior from greater gain and rendering honour according to capacity for the needy party
(Θ.14 1163b1-18). -/
theorem unequal_friendship_party_division :
    (∀ s, (unequalFriendshipParty s).share = s) ∧
      (∀ p, unequalFriendshipParty p.share = p) ∧
      Fintype.card UnequalFriendshipParty = 2 ∧
      unequalFriendshipParty .moreHonour = .superior ∧
      unequalFriendshipParty .moreGain = .needy ∧
      (∀ p : UnequalFriendshipParty, p.allottedMoreHonour = true ↔ p = .superior) ∧
      (∀ p : UnequalFriendshipParty, p.allottedMoreGain = true ↔ p = .needy) ∧
      (∀ p : UnequalFriendshipParty, p.mustRenderHonour = true ↔ p = .needy) := by
  decide

/-! ### Living-together friendships of the base vs decent (Ι.12 1172a8-14) -/

/-- Moral character of friends living together (Ι.12 1172a8-14). -/
inductive LivingTogetherCharacter where
  | base
  | decent
  deriving DecidableEq, Fintype

/-- Living-together friendships in Ι.12 1172a8-14 order. -/
inductive LivingTogetherFriendship where
  | ofTheBase
  | ofTheDecent
  deriving DecidableEq, Fintype

def LivingTogetherFriendship.character : LivingTogetherFriendship → LivingTogetherCharacter
  | .ofTheBase => .base
  | .ofTheDecent => .decent

/-- The Ι.12 1172a8-14 division of living-together friendships by moral character. -/
-- ethica:begin livingTogetherFriendship
def livingTogetherFriendship : LivingTogetherCharacter → LivingTogetherFriendship
  | .base => .ofTheBase
  | .decent => .ofTheDecent
-- ethica:end livingTogetherFriendship

/-- Whether becoming wicked (Ι.12 1172a8-10). -/
-- ethica:begin livingTogetherFriendshipWicked
def LivingTogetherFriendship.wicked : LivingTogetherFriendship → Bool
  | .ofTheBase => true
  | .ofTheDecent => false
-- ethica:end livingTogetherFriendshipWicked

/-- Whether becoming decent, growing with intercourse (Ι.12 1172a10-11). -/
-- ethica:begin livingTogetherFriendshipDecent
def LivingTogetherFriendship.decent : LivingTogetherFriendship → Bool
  | .ofTheBase => false
  | .ofTheDecent => true
-- ethica:end livingTogetherFriendshipDecent

/-- Whether friends grow better by acting and correcting one another (Ι.12 1172a9-14). -/
-- ethica:begin livingTogetherFriendshipGrowBetterCorrecting
def LivingTogetherFriendship.growBetterCorrecting : LivingTogetherFriendship → Bool
  | .ofTheBase => false
  | .ofTheDecent => true
-- ethica:end livingTogetherFriendshipGrowBetterCorrecting

/-- Living-together friendships of the base and of the decent biject with
`LivingTogetherCharacter`, contrasting wicked friendship against decent friendship in which
friends grow better by correcting one another (Ι.12 1172a8-14). -/
theorem living_together_friendship_division :
    (∀ c, (livingTogetherFriendship c).character = c) ∧
      (∀ f, livingTogetherFriendship f.character = f) ∧
      Fintype.card LivingTogetherFriendship = 2 ∧
      livingTogetherFriendship .base = .ofTheBase ∧
      livingTogetherFriendship .decent = .ofTheDecent ∧
      (∀ f : LivingTogetherFriendship, f.wicked = true ↔ f = .ofTheBase) ∧
      (∀ f : LivingTogetherFriendship, f.decent = true ↔ f = .ofTheDecent) ∧
      (∀ f : LivingTogetherFriendship, f.growBetterCorrecting = true ↔ f = .ofTheDecent) := by
  decide

/-! ### Voluntary control over actions vs states (Γ.5 1114b30-1115a3) -/

/-- Scope of voluntary control over actions vs states (Γ.5 1114b30-1115a3). -/
inductive ControlScope where
  | fromStartToEnd
  | ofBeginningOnly
  deriving DecidableEq, Fintype

/-- Actions vs character states in Γ.5 1114b30-1115a3 order. -/
inductive ActionOrState where
  | actions
  | states
  deriving DecidableEq, Fintype

def ActionOrState.scope : ActionOrState → ControlScope
  | .actions => .fromStartToEnd
  | .states => .ofBeginningOnly

/-- The Γ.5 1114b30-1115a3 division of actions vs states by scope of control. -/
-- ethica:begin actionOrState
def actionOrState : ControlScope → ActionOrState
  | .fromStartToEnd => .actions
  | .ofBeginningOnly => .states
-- ethica:end actionOrState

/-- Whether voluntary: both actions and states, though not alike (Γ.5 1114b30, 1115a2-3). -/
-- ethica:begin actionOrStateVoluntary
def ActionOrState.voluntary : ActionOrState → Bool
  | .actions => true
  | .states => true
-- ethica:end actionOrStateVoluntary

/-- Whether in our control from start to end (Γ.5 1114b31-32). -/
-- ethica:begin actionOrStateMasterFromStartToEnd
def ActionOrState.masterFromStartToEnd : ActionOrState → Bool
  | .actions => true
  | .states => false
-- ethica:end actionOrStateMasterFromStartToEnd

/-- Whether in our control at the beginning: both (Γ.5 1114b31-32). -/
-- ethica:begin actionOrStateMasterOfBeginning
def ActionOrState.masterOfBeginning : ActionOrState → Bool
  | .actions => true
  | .states => true
-- ethica:end actionOrStateMasterOfBeginning

/-- Whether particulars are known (Γ.5 1114b32-1115a1). -/
-- ethica:begin actionOrStateParticularsKnown
def ActionOrState.particularsKnown : ActionOrState → Bool
  | .actions => true
  | .states => false
-- ethica:end actionOrStateParticularsKnown

/-- Actions and states biject with `ControlScope`, are both voluntary and controlled at the
beginning, and separate full start-to-end control and known particulars as belonging to actions
alone (Γ.5 1114b30-1115a3). -/
theorem action_or_state_division :
    (∀ s, (actionOrState s).scope = s) ∧
      (∀ a, actionOrState a.scope = a) ∧
      Fintype.card ActionOrState = 2 ∧
      actionOrState .fromStartToEnd = .actions ∧
      actionOrState .ofBeginningOnly = .states ∧
      (∀ a : ActionOrState, a.voluntary = true) ∧
      (∀ a : ActionOrState, a.masterFromStartToEnd = true ↔ a = .actions) ∧
      (∀ a : ActionOrState, a.masterOfBeginning = true) ∧
      (∀ a : ActionOrState, a.particularsKnown = true ↔ a = .actions) := by
  decide

/-! ### Courage's sphere: confidence vs fear (Γ.9 1117a29-32) -/

/-- Weight of each sphere in defining courage (Γ.9 1117a29-32). -/
inductive CourageWeight where
  | lessProperly
  | moreProperly
  deriving DecidableEq, Fintype

/-- Confidence vs fear in Γ.9 1117a29-32 order. -/
inductive CourageSphere where
  | confidenceThings
  | fearfulThings
  deriving DecidableEq, Fintype

def CourageSphere.weight : CourageSphere → CourageWeight
  | .confidenceThings => .lessProperly
  | .fearfulThings => .moreProperly

/-- The Γ.9 1117a29-32 division of courage's two spheres by proper weight. -/
-- ethica:begin courageSphere
def courageSphere : CourageWeight → CourageSphere
  | .lessProperly => .confidenceThings
  | .moreProperly => .fearfulThings
-- ethica:end courageSphere

/-- Whether courage is concerned more with this sphere (Γ.9 1117a29-30). -/
-- ethica:begin courageSphereMoreProper
def CourageSphere.moreProper : CourageSphere → Bool
  | .confidenceThings => false
  | .fearfulThings => true
-- ethica:end courageSphereMoreProper

/-- Whether someone undisturbed in `a` and disposed toward it as one ought is more courageous
than toward `b` (Γ.9 1117a30-32, distinct from excessive fearlessness in Γ.7 1115b24-28). -/
-- ethica:begin courageSphereMoreCourageous
def CourageSphere.moreCourageous : CourageSphere → CourageSphere → Bool
  | .confidenceThings, .confidenceThings => false
  | .confidenceThings, .fearfulThings => false
  | .fearfulThings, .confidenceThings => true
  | .fearfulThings, .fearfulThings => false
-- ethica:end courageSphereMoreCourageous

/-- Courage's two spheres biject with `CourageWeight`, marking fearful things as the more proper
sphere and strictly ranking proper, undisturbed disposition toward fearful things as more
courageous (Γ.9 1117a29-32). -/
theorem courage_sphere_division :
    (∀ w, (courageSphere w).weight = w) ∧
      (∀ s, courageSphere s.weight = s) ∧
      Fintype.card CourageSphere = 2 ∧
      courageSphere .lessProperly = .confidenceThings ∧
      courageSphere .moreProperly = .fearfulThings ∧
      (∀ s : CourageSphere, s.moreProper = true ↔ s = .fearfulThings) ∧
      (∀ s : CourageSphere, s.moreCourageous s = false) ∧
      (∀ a b : CourageSphere, a.moreCourageous b = true → b.moreCourageous a = false) ∧
      CourageSphere.fearfulThings.moreCourageous .confidenceThings = true := by
  decide

/-! ### Courage's pleasant end vs painful surroundings (Γ.9 1117b1-16) -/

/-- Hedonic affection of courage's end vs surroundings (Γ.9 1117b1-16). -/
inductive CourageAffection where
  | pleasant
  | painfulAndGrievous
  deriving DecidableEq, Fintype

/-- The end of courage vs its surrounding circumstances in Γ.9 1117b1-16 order. -/
inductive CourageAspect where
  | theEnd
  | theSurroundings
  deriving DecidableEq, Fintype

def CourageAspect.affection : CourageAspect → CourageAffection
  | .theEnd => .pleasant
  | .theSurroundings => .painfulAndGrievous

/-- The Γ.9 1117b1-16 division of courage's end vs surroundings by hedonic affection. -/
-- ethica:begin courageAspect
def courageAspect : CourageAffection → CourageAspect
  | .pleasant => .theEnd
  | .painfulAndGrievous => .theSurroundings
-- ethica:end courageAspect

/-- Whether pleasant (Γ.9 1117b1-4, 1117b15-16). -/
-- ethica:begin courageAspectPleasant
def CourageAspect.pleasant : CourageAspect → Bool
  | .theEnd => true
  | .theSurroundings => false
-- ethica:end courageAspectPleasant

/-- Whether painful (Γ.9 1117b4-9). -/
-- ethica:begin courageAspectPainful
def CourageAspect.painful : CourageAspect → Bool
  | .theEnd => false
  | .theSurroundings => true
-- ethica:end courageAspectPainful

/-- Whether obscuring the end (Γ.9 1117b1-6). -/
-- ethica:begin courageAspectObscuresEnd
def CourageAspect.obscuresEnd : CourageAspect → Bool
  | .theEnd => false
  | .theSurroundings => true
-- ethica:end courageAspectObscuresEnd

/-- Courage's end and surrounding circumstances biject with `CourageAffection`, separating the
pleasant end from painful surroundings that obscure it (Γ.9 1117b1-16). -/
theorem courage_aspect_division :
    (∀ a, (courageAspect a).affection = a) ∧
      (∀ c, courageAspect c.affection = c) ∧
      Fintype.card CourageAspect = 2 ∧
      courageAspect .pleasant = .theEnd ∧
      courageAspect .painfulAndGrievous = .theSurroundings ∧
      (∀ c : CourageAspect, c.pleasant = true ↔ c = .theEnd) ∧
      (∀ c : CourageAspect, c.painful = true ↔ c = .theSurroundings) ∧
      (∀ c : CourageAspect, c.obscuresEnd = true ↔ c = .theSurroundings) := by
  decide

/-! ### Small-honour virtue vs magnanimity (Δ.4 1125b1-25) -/

/-- Scale of honour concerned by each honour virtue (Δ.4 1125b1-5). -/
inductive HonourScale where
  | moderateAndSmall
  | great
  deriving DecidableEq, Fintype

/-- The two honour virtues in Δ.4 1125b1-5 order. -/
inductive HonourVirtue where
  | unnamedSmallHonour
  | magnanimity
  deriving DecidableEq, Fintype

def HonourVirtue.scale : HonourVirtue → HonourScale
  | .unnamedSmallHonour => .moderateAndSmall
  | .magnanimity => .great

/-- The Δ.4 1125b1-25 division of honour virtues by scale of honour. -/
-- ethica:begin honourVirtue
def honourVirtue : HonourScale → HonourVirtue
  | .moderateAndSmall => .unnamedSmallHonour
  | .great => .magnanimity
-- ethica:end honourVirtue

/-- Whether unnamed (Δ.4 1125b17, 1125b21-22). -/
-- ethica:begin honourVirtueUnnamed
def HonourVirtue.unnamed : HonourVirtue → Bool
  | .unnamedSmallHonour => true
  | .magnanimity => false
-- ethica:end honourVirtueUnnamed

/-- Whether concerned with moderate and small honours (Δ.4 1125b4-5). -/
-- ethica:begin honourVirtueModerateAndSmall
def HonourVirtue.moderateAndSmall : HonourVirtue → Bool
  | .unnamedSmallHonour => true
  | .magnanimity => false
-- ethica:end honourVirtueModerateAndSmall

/-- The analogous wealth virtue: unnamed small-honour to magnanimity as liberality to
magnificence (Δ.4 1125b1-5). -/
-- ethica:begin honourVirtueAnalogousWealthVirtue
def HonourVirtue.analogousWealthVirtue : HonourVirtue → WealthVirtue
  | .unnamedSmallHonour => .liberality
  | .magnanimity => .magnificence
-- ethica:end honourVirtueAnalogousWealthVirtue

/-- The two honour virtues biject with `HonourScale`, mark the moderate-honour mean as unnamed,
and map bijectively onto the analogous wealth virtues of Δ.2 (Δ.4 1125b1-25). -/
theorem honour_virtue_division :
    (∀ s, (honourVirtue s).scale = s) ∧
      (∀ v, honourVirtue v.scale = v) ∧
      Fintype.card HonourVirtue = 2 ∧
      honourVirtue .moderateAndSmall = .unnamedSmallHonour ∧
      honourVirtue .great = .magnanimity ∧
      (∀ v : HonourVirtue, v.unnamed = true ↔ v = .unnamedSmallHonour) ∧
      (∀ v : HonourVirtue, v.moderateAndSmall = true ↔ v = .unnamedSmallHonour) ∧
      HonourVirtue.unnamedSmallHonour.analogousWealthVirtue = .liberality ∧
      HonourVirtue.magnanimity.analogousWealthVirtue = .magnificence := by
  decide

/-! ### Self-relation of the decent vs base (Ι.4 1166a10-b29) -/

/-- Inner concord or faction of the soul toward itself (Ι.4 1166a10-b29). -/
inductive InnerStance where
  | agreesWithSelf
  | soulInFaction
  deriving DecidableEq, Fintype

/-- Self-relation of the decent vs base person in Ι.4 1166a10-b26 order. -/
inductive SelfRelation where
  | decent
  | base
  deriving DecidableEq, Fintype

def SelfRelation.stance : SelfRelation → InnerStance
  | .decent => .agreesWithSelf
  | .base => .soulInFaction

/-- The Ι.4 1166a10-b29 division of self-relation by inner concord vs faction. -/
-- ethica:begin selfRelation
def selfRelation : InnerStance → SelfRelation
  | .agreesWithSelf => .decent
  | .soulInFaction => .base
-- ethica:end selfRelation

/-- Whether agreeing with oneself rather than differing from oneself (Ι.4 1166a13, 1166b7). -/
-- ethica:begin selfRelationAgreesWithSelf
def SelfRelation.agreesWithSelf : SelfRelation → Bool
  | .decent => true
  | .base => false
-- ethica:end selfRelationAgreesWithSelf

/-- Whether wishing to spend time with oneself rather than fleeing oneself (Ι.4 1166a23, 1166b13-14). -/
-- ethica:begin selfRelationWishesToSpendTimeWithSelf
def SelfRelation.wishesToSpendTimeWithSelf : SelfRelation → Bool
  | .decent => true
  | .base => false
-- ethica:end selfRelationWishesToSpendTimeWithSelf

/-- Whether sharing pain and joy with oneself (Ι.4 1166a27, 1166b18-19). -/
-- ethica:begin selfRelationSharesPainAndJoy
def SelfRelation.sharesPainAndJoy : SelfRelation → Bool
  | .decent => true
  | .base => false
-- ethica:end selfRelationSharesPainAndJoy

/-- Whether without regret rather than full of regret (Ι.4 1166a29, 1166b24-25). -/
-- ethica:begin selfRelationWithoutRegret
def SelfRelation.withoutRegret : SelfRelation → Bool
  | .decent => true
  | .base => false
-- ethica:end selfRelationWithoutRegret

/-- Whether disposed in a friendly way toward oneself (Ι.4 1166a10-30, 1166b25-26). -/
-- ethica:begin selfRelationFriendlyToSelf
def SelfRelation.friendlyToSelf : SelfRelation → Bool
  | .decent => true
  | .base => false
-- ethica:end selfRelationFriendlyToSelf

/-- Self-relations of the decent and base person biject with `InnerStance` and contrast every
mark of friendly self-relation against inner faction and regret (Ι.4 1166a10-b29). -/
theorem self_relation_division :
    (∀ s, (selfRelation s).stance = s) ∧
      (∀ r, selfRelation r.stance = r) ∧
      Fintype.card SelfRelation = 2 ∧
      selfRelation .agreesWithSelf = .decent ∧
      selfRelation .soulInFaction = .base ∧
      (∀ r : SelfRelation, r.agreesWithSelf = true ↔ r = .decent) ∧
      (∀ r : SelfRelation, r.wishesToSpendTimeWithSelf = true ↔ r = .decent) ∧
      (∀ r : SelfRelation, r.sharesPainAndJoy = true ↔ r = .decent) ∧
      (∀ r : SelfRelation, r.withoutRegret = true ↔ r = .decent) ∧
      (∀ r : SelfRelation, r.friendlyToSelf = true ↔ r = .decent) := by
  decide

/-! ### The blessed person's need for friends by kind (Ι.9 1169b22-1170a4) -/

/-- Degree of the blessed person's need for each kind of friend (Ι.9 1169b22-1170a4). -/
inductive BlessedNeedDegree where
  | needsNone
  | noneOrLittle
  | needsToContemplate
  deriving DecidableEq, Fintype

/-- Kinds of friends assessed for the blessed person in Ι.9 1169b23-1170a4 order. -/
inductive BlessedFriendNeed where
  | useful
  | pleasant
  | virtuous
  deriving DecidableEq, Fintype

def BlessedFriendNeed.degree : BlessedFriendNeed → BlessedNeedDegree
  | .useful => .needsNone
  | .pleasant => .noneOrLittle
  | .virtuous => .needsToContemplate

/-- The Ι.9 1169b22-1170a4 division of friends needed by the blessed person. -/
-- ethica:begin blessedFriendNeed
def blessedFriendNeed : BlessedNeedDegree → BlessedFriendNeed
  | .needsNone => .useful
  | .noneOrLittle => .pleasant
  | .needsToContemplate => .virtuous
-- ethica:end blessedFriendNeed

/-- Whether the blessed person needs these friends: `some false` for useful, `none` for pleasant
given Ι.9 1169b25-26's qualification, and `some true` for virtuous (Ι.9 1169b24-26, 1170a1-2). -/
-- ethica:begin blessedFriendNeedNeededByBlessed
def BlessedFriendNeed.neededByBlessed : BlessedFriendNeed → Option Bool
  | .useful => some false
  | .pleasant => none
  | .virtuous => some true
-- ethica:end blessedFriendNeedNeededByBlessed

/-- Corresponding species of friendship (Θ.2 1155b18-19; Ι.9 1169b23-1170a4). -/
-- ethica:begin blessedFriendNeedFriendshipKind
def BlessedFriendNeed.friendshipKind : BlessedFriendNeed → FriendshipKind
  | .useful => .utility
  | .pleasant => .pleasure
  | .virtuous => .perfect
-- ethica:end blessedFriendNeedFriendshipKind

/-- Whether enabling contemplation of fine, kindred deeds (Ι.9 1170a1-3). -/
-- ethica:begin blessedFriendNeedContemplatesFineKindredDeeds
def BlessedFriendNeed.contemplatesFineKindredDeeds : BlessedFriendNeed → Bool
  | .useful => false
  | .pleasant => false
  | .virtuous => true
-- ethica:end blessedFriendNeedContemplatesFineKindredDeeds

/-- The blessed person's need for friends by kind bijects with `BlessedNeedDegree`, aligns with
`FriendshipKind`, leaves pleasant friends qualified, and isolates virtuous friends for
contemplating fine kindred deeds (Ι.9 1169b22-1170a4). -/
theorem blessed_friend_need_division :
    (∀ d, (blessedFriendNeed d).degree = d) ∧
      (∀ n, blessedFriendNeed n.degree = n) ∧
      Fintype.card BlessedFriendNeed = 3 ∧
      blessedFriendNeed .needsNone = .useful ∧
      blessedFriendNeed .noneOrLittle = .pleasant ∧
      blessedFriendNeed .needsToContemplate = .virtuous ∧
      BlessedFriendNeed.useful.neededByBlessed = some false ∧
      BlessedFriendNeed.pleasant.neededByBlessed = none ∧
      BlessedFriendNeed.virtuous.neededByBlessed = some true ∧
      BlessedFriendNeed.useful.friendshipKind = .utility ∧
      BlessedFriendNeed.pleasant.friendshipKind = .pleasure ∧
      BlessedFriendNeed.virtuous.friendshipKind = .perfect ∧
      (∀ n : BlessedFriendNeed, n.contemplatesFineKindredDeeds = true ↔ n = .virtuous) := by
  decide

/-! ### Human vs herd living together (Ι.9 1170b10-14) -/

/-- What is shared in living together (Ι.9 1170b10-14). -/
inductive LivingTogetherSharing where
  | speechesAndThought
  | grazingInSamePlace
  deriving DecidableEq, Fintype

/-- Modes of living together in Ι.9 1170b11-14 order. -/
inductive LivingTogetherMode where
  | humans
  | cattle
  deriving DecidableEq, Fintype

def LivingTogetherMode.sharing : LivingTogetherMode → LivingTogetherSharing
  | .humans => .speechesAndThought
  | .cattle => .grazingInSamePlace

/-- The Ι.9 1170b10-14 division of human vs herd living together. -/
-- ethica:begin livingTogetherMode
def livingTogetherMode : LivingTogetherSharing → LivingTogetherMode
  | .speechesAndThought => .humans
  | .grazingInSamePlace => .cattle
-- ethica:end livingTogetherMode

/-- Whether living together means sharing speeches and thought (Ι.9 1170b11-13). -/
-- ethica:begin livingTogetherModeSharesSpeechesAndThought
def LivingTogetherMode.sharesSpeechesAndThought : LivingTogetherMode → Bool
  | .humans => true
  | .cattle => false
-- ethica:end livingTogetherModeSharesSpeechesAndThought

/-- Whether living together means grazing in the same place (Ι.9 1170b13-14). -/
-- ethica:begin livingTogetherModeGrazesInSamePlace
def LivingTogetherMode.grazesInSamePlace : LivingTogetherMode → Bool
  | .humans => false
  | .cattle => true
-- ethica:end livingTogetherModeGrazesInSamePlace

/-- Human and herd living together biject with `LivingTogetherSharing`, separating shared speech
and thought from grazing in the same place (Ι.9 1170b10-14). -/
theorem living_together_mode_division :
    (∀ s, (livingTogetherMode s).sharing = s) ∧
      (∀ m, livingTogetherMode m.sharing = m) ∧
      Fintype.card LivingTogetherMode = 2 ∧
      livingTogetherMode .speechesAndThought = .humans ∧
      livingTogetherMode .grazingInSamePlace = .cattle ∧
      (∀ m : LivingTogetherMode, m.sharesSpeechesAndThought = true ↔ m = .humans) ∧
      (∀ m : LivingTogetherMode, m.grazesInSamePlace = true ↔ m = .cattle) := by
  decide

/-! ### Friendship vs justice as the bond of the polis (Θ.1 1155a22-28) -/

/-- Mutual political need between friendship and justice (Θ.1 1155a22-28). -/
inductive PoliticalNeed where
  | needsNotOther
  | stillNeedsOther
  deriving DecidableEq, Fintype

/-- Friendship vs justice in Θ.1 1155a22-28 order. -/
inductive PolisBond where
  | friendship
  | justice
  deriving DecidableEq, Fintype

def PolisBond.need : PolisBond → PoliticalNeed
  | .friendship => .needsNotOther
  | .justice => .stillNeedsOther

/-- The Θ.1 1155a22-28 division of friendship vs justice by political need. -/
-- ethica:begin polisBond
def polisBond : PoliticalNeed → PolisBond
  | .needsNotOther => .friendship
  | .stillNeedsOther => .justice
-- ethica:end polisBond

/-- Whether lawmakers care more about `a` than `b` (Θ.1 1155a23-24). -/
-- ethica:begin polisBondLawmakersCareMore
def PolisBond.lawmakersCareMore : PolisBond → PolisBond → Bool
  | .friendship, .friendship => false
  | .friendship, .justice => true
  | .justice, .friendship => false
  | .justice, .justice => false
-- ethica:end polisBondLawmakersCareMore

/-- Whether its presence leaves no need for the other (Θ.1 1155a26-27). -/
-- ethica:begin polisBondNeedsNotOther
def PolisBond.needsNotOther : PolisBond → Bool
  | .friendship => true
  | .justice => false
-- ethica:end polisBondNeedsNotOther

/-- Whether its presence still needs the other (Θ.1 1155a27). -/
-- ethica:begin polisBondStillNeedsOther
def PolisBond.stillNeedsOther : PolisBond → Bool
  | .friendship => false
  | .justice => true
-- ethica:end polisBondStillNeedsOther

/-- Friendship and justice biject with `PoliticalNeed`, ranking friendship higher in lawmakers'
care and recording Θ.1's asymmetry of need (Θ.1 1155a22-28). -/
theorem polis_bond_division :
    (∀ n, (polisBond n).need = n) ∧
      (∀ b, polisBond b.need = b) ∧
      Fintype.card PolisBond = 2 ∧
      polisBond .needsNotOther = .friendship ∧
      polisBond .stillNeedsOther = .justice ∧
      (∀ b : PolisBond, b.lawmakersCareMore b = false) ∧
      (∀ a b : PolisBond, a.lawmakersCareMore b = true → b.lawmakersCareMore a = false) ∧
      PolisBond.friendship.lawmakersCareMore .justice = true ∧
      (∀ b : PolisBond, b.needsNotOther = true ↔ b = .friendship) ∧
      (∀ b : PolisBond, b.stillNeedsOther = true ↔ b = .justice) := by
  decide

/-! ### Primary vs likeness friendship (Θ.4 1157a16-b5) -/

/-- Ground on which each class of friendship is called friendship (Θ.4 1157a16-b5). -/
inductive FriendshipGround where
  | goodPerSe
  | incidentalLikeness
  deriving DecidableEq, Fintype

/-- Primary vs likeness friendship in Θ.4 1157a30-b5 order. -/
inductive FriendshipSense where
  | primaryAndProper
  | byLikeness
  deriving DecidableEq, Fintype

def FriendshipSense.ground : FriendshipSense → FriendshipGround
  | .primaryAndProper => .goodPerSe
  | .byLikeness => .incidentalLikeness

/-- The Θ.4 1157a16-b5 division of primary vs likeness friendship. -/
-- ethica:begin friendshipSense
def friendshipSense : FriendshipGround → FriendshipSense
  | .goodPerSe => .primaryAndProper
  | .incidentalLikeness => .byLikeness
-- ethica:end friendshipSense

/-- Whether friends unqualifiedly rather than incidentally (Θ.4 1157b3-5). -/
-- ethica:begin friendshipSenseUnqualifiedFriends
def FriendshipSense.unqualifiedFriends : FriendshipSense → Bool
  | .primaryAndProper => true
  | .byLikeness => false
-- ethica:end friendshipSenseUnqualifiedFriends

/-- Whether proof against slander (Θ.4 1157a20-25). -/
-- ethica:begin friendshipSenseSlanderProof
def FriendshipSense.slanderProof : FriendshipSense → Bool
  | .primaryAndProper => true
  | .byLikeness => false
-- ethica:end friendshipSenseSlanderProof

/-- Whether admitting base persons as friends (Θ.4 1157a16-19, 1157b1-3). -/
-- ethica:begin friendshipSenseAdmitsBase
def FriendshipSense.admitsBase : FriendshipSense → Bool
  | .primaryAndProper => false
  | .byLikeness => true
-- ethica:end friendshipSenseAdmitsBase

/-- Primary and likeness friendship biject with `FriendshipGround`, isolating unqualified,
slander-proof friendship from incidental likeness friendships open to base persons (Θ.4
1157a16-b5). -/
theorem friendship_sense_division :
    (∀ g, (friendshipSense g).ground = g) ∧
      (∀ s, friendshipSense s.ground = s) ∧
      Fintype.card FriendshipSense = 2 ∧
      friendshipSense .goodPerSe = .primaryAndProper ∧
      friendshipSense .incidentalLikeness = .byLikeness ∧
      (∀ s : FriendshipSense, s.unqualifiedFriends = true ↔ s = .primaryAndProper) ∧
      (∀ s : FriendshipSense, s.slanderProof = true ↔ s = .primaryAndProper) ∧
      (∀ s : FriendshipSense, s.admitsBase = true ↔ s = .byLikeness) := by
  decide

/-! ### Active vs dispositional friendship (Θ.5 1157b5-13) -/

/-- Whether friends are called so in activity or in state (Θ.5 1157b5-13). -/
inductive FriendshipMode where
  | inActivity
  | inState
  deriving DecidableEq, Fintype

/-- Active living together vs separation or sleep in Θ.5 1157b6-10 order. -/
inductive FriendshipActivity where
  | livingTogether
  | separatedOrAsleep
  deriving DecidableEq, Fintype

def FriendshipActivity.mode : FriendshipActivity → FriendshipMode
  | .livingTogether => .inActivity
  | .separatedOrAsleep => .inState

/-- The Θ.5 1157b5-13 division of active vs dispositional friendship. -/
-- ethica:begin friendshipActivity
def friendshipActivity : FriendshipMode → FriendshipActivity
  | .inActivity => .livingTogether
  | .inState => .separatedOrAsleep
-- ethica:end friendshipActivity

/-- Whether currently acting in a friendly way (Θ.5 1157b7-10). -/
-- ethica:begin friendshipActivityActsFriendly
def FriendshipActivity.actsFriendly : FriendshipActivity → Bool
  | .livingTogether => true
  | .separatedOrAsleep => false
-- ethica:end friendshipActivityActsFriendly

/-- Whether the condition itself dissolves friendship unqualifiedly: neither (prolonged absence
may produce forgetfulness, Θ.5 1157b10-13). -/
-- ethica:begin friendshipActivityDissolvesFriendshipUnqualified
def FriendshipActivity.dissolvesFriendshipUnqualified : FriendshipActivity → Bool
  | .livingTogether => false
  | .separatedOrAsleep => false
-- ethica:end friendshipActivityDissolvesFriendshipUnqualified

/-- Whether interrupting the activity of friendship (Θ.5 1157b8-11). -/
-- ethica:begin friendshipActivityDissolvesActivity
def FriendshipActivity.dissolvesActivity : FriendshipActivity → Bool
  | .livingTogether => false
  | .separatedOrAsleep => true
-- ethica:end friendshipActivityDissolvesActivity

/-- Active and dispositional friendship biject with `FriendshipMode`, distinguishing active
exercise from place-separation or sleep that interrupts activity without dissolving friendship
unqualifiedly (Θ.5 1157b5-13). -/
theorem friendship_activity_division :
    (∀ m, (friendshipActivity m).mode = m) ∧
      (∀ a, friendshipActivity a.mode = a) ∧
      Fintype.card FriendshipActivity = 2 ∧
      friendshipActivity .inActivity = .livingTogether ∧
      friendshipActivity .inState = .separatedOrAsleep ∧
      (∀ a : FriendshipActivity, a.actsFriendly = true ↔ a = .livingTogether) ∧
      (∀ a : FriendshipActivity, a.dissolvesFriendshipUnqualified = false) ∧
      (∀ a : FriendshipActivity, a.dissolvesActivity = true ↔ a = .separatedOrAsleep) := by
  decide

/-! ### Fondness as passion vs friendship as state (Θ.5 1157b28-32) -/

/-- Whether resembling passion or state (Θ.5 1157b28-32). -/
inductive AffectionGenus where
  | passion
  | state
  deriving DecidableEq, Fintype

/-- Fondness vs friendship in Θ.5 1157b28-32 order. -/
inductive FondnessOrFriendship where
  | fondness
  | friendship
  deriving DecidableEq, Fintype

def FondnessOrFriendship.genus : FondnessOrFriendship → AffectionGenus
  | .fondness => .passion
  | .friendship => .state

/-- The Θ.5 1157b28-32 division of fondness vs friendship as passion vs state. -/
-- ethica:begin fondnessOrFriendship
def fondnessOrFriendship : AffectionGenus → FondnessOrFriendship
  | .passion => .fondness
  | .state => .friendship
-- ethica:end fondnessOrFriendship

/-- Corresponding `SoulOccurrence` of Β.5 1105b20 (Θ.5 1157b28-29). -/
-- ethica:begin fondnessOrFriendshipSoulOccurrence
def FondnessOrFriendship.soulOccurrence : FondnessOrFriendship → SoulOccurrence
  | .fondness => .passion
  | .friendship => .state
-- ethica:end fondnessOrFriendshipSoulOccurrence

/-- Whether proceeding with choice from state (Θ.5 1157b30-32). -/
-- ethica:begin fondnessOrFriendshipWithChoice
def FondnessOrFriendship.withChoice : FondnessOrFriendship → Bool
  | .fondness => false
  | .friendship => true
-- ethica:end fondnessOrFriendshipWithChoice

/-- Whether occurring no less toward inanimate things (Θ.5 1157b29-30; cf. Θ.2 1155b27-31). -/
-- ethica:begin fondnessOrFriendshipTowardInanimate
def FondnessOrFriendship.towardInanimate : FondnessOrFriendship → Bool
  | .fondness => true
  | .friendship => false
-- ethica:end fondnessOrFriendshipTowardInanimate

/-- Fondness and friendship biject with `AffectionGenus`, map into Β.5's `SoulOccurrence`, and
separate choice-from-state from passion occurring no less toward inanimate things (Θ.5
1157b28-32). -/
theorem fondness_or_friendship_division :
    (∀ g, (fondnessOrFriendship g).genus = g) ∧
      (∀ f, fondnessOrFriendship f.genus = f) ∧
      Fintype.card FondnessOrFriendship = 2 ∧
      fondnessOrFriendship .passion = .fondness ∧
      fondnessOrFriendship .state = .friendship ∧
      FondnessOrFriendship.fondness.soulOccurrence = .passion ∧
      FondnessOrFriendship.friendship.soulOccurrence = .state ∧
      (∀ f : FondnessOrFriendship, f.withChoice = true ↔ f = .friendship) ∧
      (∀ f : FondnessOrFriendship, f.towardInanimate = true ↔ f = .fondness) := by
  decide

/-! ### Secondary friendships: pleasure vs utility (Θ.6 1158a18-22) -/

/-- Character of each secondary friendship (Θ.6 1158a18-22). -/
inductive LesserCharacter where
  | moreLiberal
  | commercial
  deriving DecidableEq, Fintype

/-- Pleasure vs utility friendship in Θ.6 1158a18-22 order. -/
inductive LesserFriendship where
  | byPleasure
  | byUtility
  deriving DecidableEq, Fintype

def LesserFriendship.character : LesserFriendship → LesserCharacter
  | .byPleasure => .moreLiberal
  | .byUtility => .commercial

/-- The Θ.6 1158a18-22 division comparing pleasure vs utility friendship. -/
-- ethica:begin lesserFriendship
def lesserFriendship : LesserCharacter → LesserFriendship
  | .moreLiberal => .byPleasure
  | .commercial => .byUtility
-- ethica:end lesserFriendship

/-- Whether `a` more closely resembles friendship than `b` when the same things come from both
and they take delight in each other or the same things (Θ.6 1158a18-21). -/
-- ethica:begin lesserFriendshipMoreLikeFriendship
def LesserFriendship.moreLikeFriendship : LesserFriendship → LesserFriendship → Bool
  | .byPleasure, .byPleasure => false
  | .byPleasure, .byUtility => true
  | .byUtility, .byPleasure => false
  | .byUtility, .byUtility => false
-- ethica:end lesserFriendshipMoreLikeFriendship

/-- Whether more liberal (Θ.6 1158a21). -/
-- ethica:begin lesserFriendshipMoreLiberal
def LesserFriendship.moreLiberal : LesserFriendship → Bool
  | .byPleasure => true
  | .byUtility => false
-- ethica:end lesserFriendshipMoreLiberal

/-- Whether characteristic of commercial people (Θ.6 1158a21-22). -/
-- ethica:begin lesserFriendshipCommercial
def LesserFriendship.commercial : LesserFriendship → Bool
  | .byPleasure => false
  | .byUtility => true
-- ethica:end lesserFriendshipCommercial

/-- Corresponding `FriendshipKind` (Θ.2 1155b18-19; Θ.6 1158a18-22). -/
-- ethica:begin lesserFriendshipKind
def LesserFriendship.kind : LesserFriendship → FriendshipKind
  | .byPleasure => .pleasure
  | .byUtility => .utility
-- ethica:end lesserFriendshipKind

/-- The two secondary friendships biject with `LesserCharacter`, align with `FriendshipKind`,
and rank reciprocal pleasure friendship closer to friendship and more liberal than commercial
utility (Θ.6 1158a18-22). -/
theorem lesser_friendship_division :
    (∀ c, (lesserFriendship c).character = c) ∧
      (∀ l, lesserFriendship l.character = l) ∧
      Fintype.card LesserFriendship = 2 ∧
      lesserFriendship .moreLiberal = .byPleasure ∧
      lesserFriendship .commercial = .byUtility ∧
      (∀ l : LesserFriendship, l.moreLikeFriendship l = false) ∧
      (∀ a b : LesserFriendship,
        a.moreLikeFriendship b = true → b.moreLikeFriendship a = false) ∧
      LesserFriendship.byPleasure.moreLikeFriendship .byUtility = true ∧
      (∀ l : LesserFriendship, l.moreLiberal = true ↔ l = .byPleasure) ∧
      (∀ l : LesserFriendship, l.commercial = true ↔ l = .byUtility) ∧
      LesserFriendship.byPleasure.kind = .pleasure ∧
      LesserFriendship.byUtility.kind = .utility := by
  decide

/-! ### Individual vs polis scope of the human good (Α.2 1094b7-10) -/

/-- Community whose good is considered (Α.2 1094b7-10). -/
inductive GoodCommunity where
  | oneAlone
  | polisAndNations
  deriving DecidableEq, Fintype

/-- Scope of the human good in Α.2 1094b7-10 order. -/
inductive GoodScope where
  | ofOneAlone
  | ofNationAndCities
  deriving DecidableEq, Fintype

def GoodScope.community : GoodScope → GoodCommunity
  | .ofOneAlone => .oneAlone
  | .ofNationAndCities => .polisAndNations

/-- The Α.2 1094b7-10 division of the scope of the human good. -/
-- ethica:begin goodScope
def goodScope : GoodCommunity → GoodScope
  | .oneAlone => .ofOneAlone
  | .polisAndNations => .ofNationAndCities
-- ethica:end goodScope

/-- Whether desirable to attain and preserve (Α.2 1094b9-10). -/
-- ethica:begin goodScopeDesirable
def GoodScope.desirable : GoodScope → Bool
  | .ofOneAlone => true
  | .ofNationAndCities => true
-- ethica:end goodScopeDesirable

/-- Whether `a` is greater and more complete to attain and preserve than `b` (Α.2 1094b7-9). -/
-- ethica:begin goodScopeGreaterAndMoreComplete
def GoodScope.greaterAndMoreComplete : GoodScope → GoodScope → Bool
  | .ofOneAlone, .ofOneAlone => false
  | .ofOneAlone, .ofNationAndCities => false
  | .ofNationAndCities, .ofOneAlone => true
  | .ofNationAndCities, .ofNationAndCities => false
-- ethica:end goodScopeGreaterAndMoreComplete

/-- Whether `a` is nobler and more divine than `b` (Α.2 1094b10). -/
-- ethica:begin goodScopeNoblerAndMoreDivine
def GoodScope.noblerAndMoreDivine : GoodScope → GoodScope → Bool
  | .ofOneAlone, .ofOneAlone => false
  | .ofOneAlone, .ofNationAndCities => false
  | .ofNationAndCities, .ofOneAlone => true
  | .ofNationAndCities, .ofNationAndCities => false
-- ethica:end goodScopeNoblerAndMoreDivine

/-- Individual and polis/national scopes of the human good biject with `GoodCommunity`, are both
desirable, and strictly rank nation and cities as greater/more complete and nobler/more divine
(Α.2 1094b7-10). -/
theorem good_scope_division :
    (∀ c, (goodScope c).community = c) ∧
      (∀ s, goodScope s.community = s) ∧
      Fintype.card GoodScope = 2 ∧
      goodScope .oneAlone = .ofOneAlone ∧
      goodScope .polisAndNations = .ofNationAndCities ∧
      (∀ s : GoodScope, s.desirable = true) ∧
      (∀ s : GoodScope, s.greaterAndMoreComplete s = false) ∧
      (∀ a b : GoodScope,
        a.greaterAndMoreComplete b = true → b.greaterAndMoreComplete a = false) ∧
      GoodScope.ofNationAndCities.greaterAndMoreComplete .ofOneAlone = true ∧
      (∀ s : GoodScope, s.noblerAndMoreDivine s = false) ∧
      (∀ a b : GoodScope,
        a.noblerAndMoreDivine b = true → b.noblerAndMoreDivine a = false) ∧
      GoodScope.ofNationAndCities.noblerAndMoreDivine .ofOneAlone = true := by
  decide

/-! ### Fitting vs passion-led listener of politics (Α.3 1095a2-11) -/

/-- Way of life of the listener, by passion vs reason rather than age (Α.3 1095a6-11). -/
inductive ListenerLife where
  | byPassion
  | byReason
  deriving DecidableEq, Fintype

/-- Listener of politics in Α.3 1095a2-11 order. -/
inductive PoliticsListener where
  | livingByPassion
  | actingByReason
  deriving DecidableEq, Fintype

def PoliticsListener.life : PoliticsListener → ListenerLife
  | .livingByPassion => .byPassion
  | .actingByReason => .byReason

/-- The Α.3 1095a2-11 division of listeners of politics. -/
-- ethica:begin politicsListener
def politicsListener : ListenerLife → PoliticsListener
  | .byPassion => .livingByPassion
  | .byReason => .actingByReason
-- ethica:end politicsListener

/-- Whether a fitting listener of politics (Α.3 1095a2-3, 1095a6-11). -/
-- ethica:begin politicsListenerFitting
def PoliticsListener.fitting : PoliticsListener → Bool
  | .livingByPassion => false
  | .actingByReason => true
-- ethica:end politicsListenerFitting

/-- Whether knowledge becomes profitless, as for the acratic (Α.3 1095a8-9). -/
-- ethica:begin politicsListenerKnowledgeProfitless
def PoliticsListener.knowledgeProfitless : PoliticsListener → Bool
  | .livingByPassion => true
  | .actingByReason => false
-- ethica:end politicsListenerKnowledgeProfitless

/-- Whether knowing about these matters would be of great benefit (Α.3 1095a10-11). -/
-- ethica:begin politicsListenerKnowledgeBeneficial
def PoliticsListener.knowledgeBeneficial : PoliticsListener → Bool
  | .livingByPassion => false
  | .actingByReason => true
-- ethica:end politicsListenerKnowledgeBeneficial

/-- Listeners of politics biject with `ListenerLife`, opposing the passion-led listener for whom
knowledge is profitless against the reason-led agent for whom it is fitting and highly beneficial
(Α.3 1095a2-11). -/
theorem politics_listener_division :
    (∀ l, (politicsListener l).life = l) ∧
      (∀ p, politicsListener p.life = p) ∧
      Fintype.card PoliticsListener = 2 ∧
      politicsListener .byPassion = .livingByPassion ∧
      politicsListener .byReason = .actingByReason ∧
      (∀ p : PoliticsListener, p.fitting = true ↔ p = .actingByReason) ∧
      (∀ p : PoliticsListener, p.knowledgeProfitless = !p.fitting) ∧
      (∀ p : PoliticsListener, p.knowledgeBeneficial = p.fitting) := by
  decide

/-! ### Fortunes of friends around the living vs the dead (Α.11 1101a22-b9) -/

/-- Condition of the subject affected by friends' fortunes (Α.11 1101a31-b9). -/
inductive LifeCondition where
  | living
  | departed
  deriving DecidableEq, Fintype

/-- Fortunes of friends happening around the living vs the dead in Α.11 1101a22-b9 order. -/
inductive FriendsFortune where
  | aroundLiving
  | aroundDead
  deriving DecidableEq, Fintype

def FriendsFortune.condition : FriendsFortune → LifeCondition
  | .aroundLiving => .living
  | .aroundDead => .departed

/-- The Α.11 1101a22-b9 division of friends' fortunes around the living vs the dead. -/
-- ethica:begin friendsFortune
def friendsFortune : LifeCondition → FriendsFortune
  | .living => .aroundLiving
  | .departed => .aroundDead
-- ethica:end friendsFortune

/-- Whether contributing something (Α.11 1101a22-24, 1101a28-31, 1101b5-7). -/
-- ethica:begin friendsFortuneContributesSomething
def FriendsFortune.contributesSomething : FriendsFortune → Bool
  | .aroundLiving => true
  | .aroundDead => true
-- ethica:end friendsFortuneContributesSomething

/-- Whether capable of changing blessedness: `some false` for the dead even if not weak and
small (Α.11 1101b1-9), `none` for the living where magnitude governs per `FortuneEvent`
(Α.10 1100b22-1101a13). -/
-- ethica:begin friendsFortuneChangesBlessedness
def FriendsFortune.changesBlessedness : FriendsFortune → Option Bool
  | .aroundLiving => none
  | .aroundDead => some false
-- ethica:end friendsFortuneChangesBlessedness

/-- Friends' fortunes around the living and around the dead biject with `LifeCondition`, both
contribute something, and cannot change blessedness for the dead while leaving living cases
governed by magnitude as `none` (Α.11 1101a22-b9). -/
theorem friends_fortune_division :
    (∀ c, (friendsFortune c).condition = c) ∧
      (∀ f, friendsFortune f.condition = f) ∧
      Fintype.card FriendsFortune = 2 ∧
      friendsFortune .living = .aroundLiving ∧
      friendsFortune .departed = .aroundDead ∧
      (∀ f : FriendsFortune, f.contributesSomething = true) ∧
      FriendsFortune.aroundLiving.changesBlessedness = none ∧
      FriendsFortune.aroundDead.changesBlessedness = some false := by
  decide

/-! ### Measure of activities: deficiency, excess, and proportion (Β.2 1104a11-27) -/

/-- Quantitative order of activities affecting states (Β.2 1104a11-27). -/
inductive QuantityOrder where
  | deficiency
  | excess
  | proportion
  deriving DecidableEq, Fintype

/-- Measure of activities in Β.2 1104a12-18 order. -/
inductive ActivityMeasure where
  | deficient
  | excessive
  | proportionate
  deriving DecidableEq, Fintype

def ActivityMeasure.order : ActivityMeasure → QuantityOrder
  | .deficient => .deficiency
  | .excessive => .excess
  | .proportionate => .proportion

/-- The Β.2 1104a11-27 division of activity measure by quantity. -/
-- ethica:begin activityMeasure
def activityMeasure : QuantityOrder → ActivityMeasure
  | .deficiency => .deficient
  | .excess => .excessive
  | .proportion => .proportionate
-- ethica:end activityMeasure

/-- Whether destroying the state (Β.2 1104a12-17, 1104a25-26). -/
-- ethica:begin activityMeasureDestroys
def ActivityMeasure.destroys : ActivityMeasure → Bool
  | .deficient => true
  | .excessive => true
  | .proportionate => false
-- ethica:end activityMeasureDestroys

/-- Whether producing, increasing, and preserving the state (Β.2 1104a17-18, 1104a26-27). -/
-- ethica:begin activityMeasureProducesIncreasesPreserves
def ActivityMeasure.producesIncreasesPreserves : ActivityMeasure → Bool
  | .deficient => false
  | .excessive => false
  | .proportionate => true
-- ethica:end activityMeasureProducesIncreasesPreserves

/-- Deficient, excessive, and proportionate activities biject with `QuantityOrder`, partitioning
state-destroying extremes from state-producing, increasing, and preserving proportion
(Β.2 1104a11-27). -/
theorem activity_measure_division :
    (∀ o, (activityMeasure o).order = o) ∧
      (∀ m, activityMeasure m.order = m) ∧
      Fintype.card ActivityMeasure = 3 ∧
      activityMeasure .deficiency = .deficient ∧
      activityMeasure .excess = .excessive ∧
      activityMeasure .proportion = .proportionate ∧
      (∀ m : ActivityMeasure, m.destroys = true ↔ m = .deficient ∨ m = .excessive) ∧
      (∀ m : ActivityMeasure, m.producesIncreasesPreserves = !m.destroys) := by
  decide

/-! ### Ordering the two extremes when aiming at the mean (Β.9 1109a30-35) -/

/-- Degree of error of each extreme (Β.9 1109a32-33). -/
inductive ExtremeErrorDegree where
  | moreErroneous
  | lessErroneous
  deriving DecidableEq, Fintype

/-- The two extremes ordered for aiming at the mean in Β.9 1109a30-35 order. -/
inductive ExtremeRank where
  | moreOpposed
  | lessOpposed
  deriving DecidableEq, Fintype

def ExtremeRank.errorDegree : ExtremeRank → ExtremeErrorDegree
  | .moreOpposed => .moreErroneous
  | .lessOpposed => .lessErroneous

/-- The Β.9 1109a30-35 division of the two extremes by error degree. -/
-- ethica:begin extremeRank
def extremeRank : ExtremeErrorDegree → ExtremeRank
  | .moreErroneous => .moreOpposed
  | .lessErroneous => .lessOpposed
-- ethica:end extremeRank

/-- Whether one must first steer clear of this extreme (Β.9 1109a30-31). -/
-- ethica:begin extremeRankSteerClearFirst
def ExtremeRank.steerClearFirst : ExtremeRank → Bool
  | .moreOpposed => true
  | .lessOpposed => false
-- ethica:end extremeRankSteerClearFirst

/-- Whether `a` is more erroneous than `b` (Β.9 1109a32-33). -/
-- ethica:begin extremeRankMoreErroneous
def ExtremeRank.moreErroneous : ExtremeRank → ExtremeRank → Bool
  | .moreOpposed, .moreOpposed => false
  | .moreOpposed, .lessOpposed => true
  | .lessOpposed, .moreOpposed => false
  | .lessOpposed, .lessOpposed => false
-- ethica:end extremeRankMoreErroneous

/-- Whether to be taken as the least of evils on the second-best tack (Β.9 1109a33-35). -/
-- ethica:begin extremeRankSecondBestTack
def ExtremeRank.secondBestTack : ExtremeRank → Bool
  | .moreOpposed => false
  | .lessOpposed => true
-- ethica:end extremeRankSecondBestTack

/-- The more opposed and less opposed extremes biject with `ExtremeErrorDegree`, strictly rank
the more opposed as more erroneous, and divide first avoidance from the second-best tack
(Β.9 1109a30-35). -/
theorem extreme_rank_division :
    (∀ d, (extremeRank d).errorDegree = d) ∧
      (∀ r, extremeRank r.errorDegree = r) ∧
      Fintype.card ExtremeRank = 2 ∧
      extremeRank .moreErroneous = .moreOpposed ∧
      extremeRank .lessErroneous = .lessOpposed ∧
      (∀ r : ExtremeRank, r.steerClearFirst = true ↔ r = .moreOpposed) ∧
      (∀ r : ExtremeRank, r.secondBestTack = !r.steerClearFirst) ∧
      (∀ r : ExtremeRank, r.moreErroneous r = false) ∧
      (∀ a b : ExtremeRank, a.moreErroneous b = true → b.moreErroneous a = false) ∧
      ExtremeRank.moreOpposed.moreErroneous .lessOpposed = true := by
  decide

/-! ### Merely true vs determined right-reason account (Ζ.1 1138b18-34) -/

/-- Standard of clarity of an account of right reason (Ζ.1 1138b25-34). -/
inductive ClarityStandard where
  | merelyTrue
  | alsoDetermined
  deriving DecidableEq, Fintype

/-- Account of the mean and right reason in Ζ.1 1138b18-34 order. -/
inductive MeanAccount where
  | trueNotClear
  | determined
  deriving DecidableEq, Fintype

def MeanAccount.standard : MeanAccount → ClarityStandard
  | .trueNotClear => .merelyTrue
  | .determined => .alsoDetermined

/-- The Ζ.1 1138b18-34 division of accounts of right reason by clarity standard. -/
-- ethica:begin meanAccount
def meanAccount : ClarityStandard → MeanAccount
  | .merelyTrue => .trueNotClear
  | .alsoDetermined => .determined
-- ethica:end meanAccount

/-- Whether true: both accounts (Ζ.1 1138b25-26, 1138b32-33). -/
-- ethica:begin meanAccountTrue
def MeanAccount.isTrue : MeanAccount → Bool
  | .trueNotClear => true
  | .determined => true
-- ethica:end meanAccountTrue

/-- Whether clear and determined (Ζ.1 1138b25-26, 1138b33-34). -/
-- ethica:begin meanAccountClearAndDetermined
def MeanAccount.clearAndDetermined : MeanAccount → Bool
  | .trueNotClear => false
  | .determined => true
-- ethica:end meanAccountClearAndDetermined

/-- Whether defining what right reason is and its standard (Ζ.1 1138b33-34). -/
-- ethica:begin meanAccountDefinesRightReason
def MeanAccount.definesRightReason : MeanAccount → Bool
  | .trueNotClear => false
  | .determined => true
-- ethica:end meanAccountDefinesRightReason

/-- Merely true and determined accounts of the mean biject with `ClarityStandard`, are both true,
and isolate the determined account as clear and defining right reason (Ζ.1 1138b18-34). -/
theorem mean_account_division :
    (∀ s, (meanAccount s).standard = s) ∧
      (∀ a, meanAccount a.standard = a) ∧
      Fintype.card MeanAccount = 2 ∧
      meanAccount .merelyTrue = .trueNotClear ∧
      meanAccount .alsoDetermined = .determined ∧
      (∀ a : MeanAccount, a.isTrue = true) ∧
      (∀ a : MeanAccount, a.clearAndDetermined = true ↔ a = .determined) ∧
      (∀ a : MeanAccount, a.definesRightReason = a.clearAndDetermined) := by
  decide

/-! ### The three VII.2 cognitive aporiai on acrasia (Η.2 1145b21-1146a9) -/

/-- Opposing cognitive grasp considered in the VII.2 aporiai (Η.2 1145b21-1146a9). -/
inductive OpposingGrasp where
  | science
  | opinion
  | practicalWisdom
  deriving DecidableEq, Fintype

/-- The three cognitive aporiai on acrasia in Η.2 1145b21-1146a9 order. -/
inductive AcrasiaAporia where
  | socratesArgument
  | quietOpinion
  | opposingPracticalWisdom
  deriving DecidableEq, Fintype

def AcrasiaAporia.grasp : AcrasiaAporia → OpposingGrasp
  | .socratesArgument => .science
  | .quietOpinion => .opinion
  | .opposingPracticalWisdom => .practicalWisdom

/-- The Η.2 1145b21-1146a9 division of cognitive aporiai on acrasia. -/
-- ethica:begin acrasiaAporia
def acrasiaAporia : OpposingGrasp → AcrasiaAporia
  | .science => .socratesArgument
  | .opinion => .quietOpinion
  | .practicalWisdom => .opposingPracticalWisdom
-- ethica:end acrasiaAporia

/-- Whether denying that acrasia exists, contradicting the phenomena (Η.2 1145b25-28). -/
-- ethica:begin acrasiaAporiaDeniesAcrasia
def AcrasiaAporia.deniesAcrasia : AcrasiaAporia → Bool
  | .socratesArgument => true
  | .quietOpinion => false
  | .opposingPracticalWisdom => false
-- ethica:end acrasiaAporiaDeniesAcrasia

/-- Whether Η.2 1145b35-1146a4 pronounces that failure to abide is pardonable (`some true` on
quiet opinion; `none` on the other two). -/
-- ethica:begin acrasiaAporiaMakesPardonable
def AcrasiaAporia.makesPardonable : AcrasiaAporia → Option Bool
  | .socratesArgument => none
  | .quietOpinion => some true
  | .opposingPracticalWisdom => none
-- ethica:end acrasiaAporiaMakesPardonable

/-- Whether entailing the absurdity that the same person is both phronimos and acratic
(Η.2 1146a4-9). -/
-- ethica:begin acrasiaAporiaSimultaneousPhronimosAcratic
def AcrasiaAporia.simultaneousPhronimosAcratic : AcrasiaAporia → Bool
  | .socratesArgument => false
  | .quietOpinion => false
  | .opposingPracticalWisdom => true
-- ethica:end acrasiaAporiaSimultaneousPhronimosAcratic

/-- The three VII.2 cognitive aporiai biject with `OpposingGrasp`, separating Socrates's denial
of acrasia, quiet opinion's pardonability, and opposing practical wisdom's contradiction
(Η.2 1145b21-1146a9). -/
theorem acrasia_aporia_division :
    (∀ g, (acrasiaAporia g).grasp = g) ∧
      (∀ a, acrasiaAporia a.grasp = a) ∧
      Fintype.card AcrasiaAporia = 3 ∧
      acrasiaAporia .science = .socratesArgument ∧
      acrasiaAporia .opinion = .quietOpinion ∧
      acrasiaAporia .practicalWisdom = .opposingPracticalWisdom ∧
      (∀ a : AcrasiaAporia, a.deniesAcrasia = true ↔ a = .socratesArgument) ∧
      AcrasiaAporia.socratesArgument.makesPardonable = none ∧
      AcrasiaAporia.quietOpinion.makesPardonable = some true ∧
      AcrasiaAporia.opposingPracticalWisdom.makesPardonable = none ∧
      (∀ a : AcrasiaAporia,
        a.simultaneousPhronimosAcratic = true ↔ a = .opposingPracticalWisdom) := by
  decide

/-! ### Acratic vs wicked in the city-and-laws analogy (Η.10 1152a15-24) -/

/-- Relation to laws in the Η.10 1152a20-24 city analogy. -/
inductive LawRelation where
  | goodLawsUnused
  | badLawsUsed
  deriving DecidableEq, Fintype

/-- Acratic vs wicked person in Η.10 1152a20-24 order. -/
inductive AcraticOrWicked where
  | acratic
  | wicked
  deriving DecidableEq, Fintype

def AcraticOrWicked.lawRelation : AcraticOrWicked → LawRelation
  | .acratic => .goodLawsUnused
  | .wicked => .badLawsUsed

/-- The Η.10 1152a15-24 division of acratic vs wicked by the city-and-laws analogy. -/
-- ethica:begin acraticOrWicked
def acraticOrWicked : LawRelation → AcraticOrWicked
  | .goodLawsUnused => .acratic
  | .badLawsUsed => .wicked
-- ethica:end acraticOrWicked

/-- Whether having good laws in the city analogy (Η.10 1152a20-24). -/
-- ethica:begin acraticOrWickedHasGoodLaws
def AcraticOrWicked.hasGoodLaws : AcraticOrWicked → Bool
  | .acratic => true
  | .wicked => false
-- ethica:end acraticOrWickedHasGoodLaws

/-- Whether using the laws in the city analogy (Η.10 1152a20-24). -/
-- ethica:begin acraticOrWickedUsesLaws
def AcraticOrWicked.usesLaws : AcraticOrWicked → Bool
  | .acratic => false
  | .wicked => true
-- ethica:end acraticOrWickedUsesLaws

/-- Whether having a decent choice (Η.10 1152a16-17, 1152a23-24). -/
-- ethica:begin acraticOrWickedDecentChoice
def AcraticOrWicked.decentChoice : AcraticOrWicked → Bool
  | .acratic => true
  | .wicked => false
-- ethica:end acraticOrWickedDecentChoice

/-- Whether half-wicked rather than unqualifiedly wicked (Η.10 1152a16-17). -/
-- ethica:begin acraticOrWickedHalfWicked
def AcraticOrWicked.halfWicked : AcraticOrWicked → Bool
  | .acratic => true
  | .wicked => false
-- ethica:end acraticOrWickedHalfWicked

/-- Acratic and wicked biject with `LawRelation`, contrasting good unused laws, decent choice,
and half-wickedness against using bad laws (Η.10 1152a15-24). -/
theorem acratic_or_wicked_division :
    (∀ r, (acraticOrWicked r).lawRelation = r) ∧
      (∀ p, acraticOrWicked p.lawRelation = p) ∧
      Fintype.card AcraticOrWicked = 2 ∧
      acraticOrWicked .goodLawsUnused = .acratic ∧
      acraticOrWicked .badLawsUsed = .wicked ∧
      (∀ p : AcraticOrWicked, p.hasGoodLaws = true ↔ p = .acratic) ∧
      (∀ p : AcraticOrWicked, p.usesLaws = !p.hasGoodLaws) ∧
      (∀ p : AcraticOrWicked, p.decentChoice = p.hasGoodLaws) ∧
      (∀ p : AcraticOrWicked, p.halfWicked = p.hasGoodLaws) := by
  decide

/-! ### Habituated vs natural acrasia curability (Η.10 1152a27-33) -/

/-- Source of acrasia: habit vs nature (Η.10 1152a29-33). -/
inductive AcrasiaSource where
  | habit
  | nature
  deriving DecidableEq, Fintype

/-- Habituated vs natural acrasia in Η.10 1152a29 order. -/
inductive AcrasiaOrigin where
  | byHabituation
  | natural
  deriving DecidableEq, Fintype

def AcrasiaOrigin.source : AcrasiaOrigin → AcrasiaSource
  | .byHabituation => .habit
  | .natural => .nature

/-- The Η.10 1152a27-33 division of habituated vs natural acrasia. -/
-- ethica:begin acrasiaOrigin
def acrasiaOrigin : AcrasiaSource → AcrasiaOrigin
  | .habit => .byHabituation
  | .nature => .natural
-- ethica:end acrasiaOrigin

/-- Whether `a` is more curable than `b` (Η.10 1152a27-29). -/
-- ethica:begin acrasiaOriginMoreCurable
def AcrasiaOrigin.moreCurable : AcrasiaOrigin → AcrasiaOrigin → Bool
  | .byHabituation, .byHabituation => false
  | .byHabituation, .natural => true
  | .natural, .byHabituation => false
  | .natural, .natural => false
-- ethica:end acrasiaOriginMoreCurable

/-- Whether `a`'s source is easier to alter than `b`'s (Η.10 1152a29-30). -/
-- ethica:begin acrasiaOriginEasierToAlter
def AcrasiaOrigin.easierToAlter : AcrasiaOrigin → AcrasiaOrigin → Bool
  | .byHabituation, .byHabituation => false
  | .byHabituation, .natural => true
  | .natural, .byHabituation => false
  | .natural, .natural => false
-- ethica:end acrasiaOriginEasierToAlter

/-- Habituated and natural acrasia biject with `AcrasiaSource` and strictly rank habituated
acrasia as more curable and easier to alter than natural acrasia (Η.10 1152a27-33). -/
theorem acrasia_origin_division :
    (∀ s, (acrasiaOrigin s).source = s) ∧
      (∀ o, acrasiaOrigin o.source = o) ∧
      Fintype.card AcrasiaOrigin = 2 ∧
      acrasiaOrigin .habit = .byHabituation ∧
      acrasiaOrigin .nature = .natural ∧
      (∀ o : AcrasiaOrigin, o.moreCurable o = false) ∧
      (∀ a b : AcrasiaOrigin, a.moreCurable b = true → b.moreCurable a = false) ∧
      AcrasiaOrigin.byHabituation.moreCurable .natural = true ∧
      (∀ o : AcrasiaOrigin, o.easierToAlter o = false) ∧
      (∀ a b : AcrasiaOrigin, a.easierToAlter b = true → b.easierToAlter a = false) ∧
      AcrasiaOrigin.byHabituation.easierToAlter .natural = true := by
  decide

/-! ### Seeming bad pleasures (Η.12 1152b26-33) -/

/-- Choiceworthiness qualification of seeming bad pleasures (Η.12 1152b28-33). -/
inductive ChoiceworthinessBound where
  | forThisSubject
  | brieflyAtATime
  | painfulRemedial
  deriving DecidableEq, Fintype

/-- The three classes of seeming bad pleasures in Η.12 1152b28-33 order. -/
inductive SeemingBadPleasure where
  | choiceworthyForThis
  | choiceworthyBriefly
  | merelyApparent
  deriving DecidableEq, Fintype

def SeemingBadPleasure.bound : SeemingBadPleasure → ChoiceworthinessBound
  | .choiceworthyForThis => .forThisSubject
  | .choiceworthyBriefly => .brieflyAtATime
  | .merelyApparent => .painfulRemedial

/-- The Η.12 1152b26-33 division of seeming bad pleasures. -/
-- ethica:begin seemingBadPleasure
def seemingBadPleasure : ChoiceworthinessBound → SeemingBadPleasure
  | .forThisSubject => .choiceworthyForThis
  | .brieflyAtATime => .choiceworthyBriefly
  | .painfulRemedial => .merelyApparent
-- ethica:end seemingBadPleasure

/-- Whether unqualifiedly choiceworthy: none of the three (Η.12 1152b29-33). -/
-- ethica:begin seemingBadPleasureUnqualifiedChoiceworthy
def SeemingBadPleasure.unqualifiedChoiceworthy : SeemingBadPleasure → Bool
  | .choiceworthyForThis => false
  | .choiceworthyBriefly => false
  | .merelyApparent => false
-- ethica:end seemingBadPleasureUnqualifiedChoiceworthy

/-- Whether choiceworthy for this subject (Η.12 1152b29-31). -/
-- ethica:begin seemingBadPleasureChoiceworthyForThis
def SeemingBadPleasure.isChoiceworthyForThis : SeemingBadPleasure → Bool
  | .choiceworthyForThis => true
  | .choiceworthyBriefly => false
  | .merelyApparent => false
-- ethica:end seemingBadPleasureChoiceworthyForThis

/-- Whether not even a pleasure, only apparent (Η.12 1152b31-33). -/
-- ethica:begin seemingBadPleasureMerelyApparent
def SeemingBadPleasure.isMerelyApparent : SeemingBadPleasure → Bool
  | .choiceworthyForThis => false
  | .choiceworthyBriefly => false
  | .merelyApparent => true
-- ethica:end seemingBadPleasureMerelyApparent

/-- The three classes of seeming bad pleasures biject with `ChoiceworthinessBound`, are never
unqualifiedly choiceworthy, and isolate subject-relative choiceworthiness from merely apparent
painful remedies (Η.12 1152b26-33). -/
theorem seeming_bad_pleasure_division :
    (∀ b, (seemingBadPleasure b).bound = b) ∧
      (∀ p, seemingBadPleasure p.bound = p) ∧
      Fintype.card SeemingBadPleasure = 3 ∧
      seemingBadPleasure .forThisSubject = .choiceworthyForThis ∧
      seemingBadPleasure .brieflyAtATime = .choiceworthyBriefly ∧
      seemingBadPleasure .painfulRemedial = .merelyApparent ∧
      (∀ p : SeemingBadPleasure, p.unqualifiedChoiceworthy = false) ∧
      (∀ p : SeemingBadPleasure, p.isChoiceworthyForThis = true ↔ p = .choiceworthyForThis) ∧
      (∀ p : SeemingBadPleasure, p.isMerelyApparent = true ↔ p = .merelyApparent) := by
  decide

/-! ### Replenishing vs settled pleasure states (Η.12 1152b33-1153a15) -/

/-- State of nature in pleasure: replenishing vs settled (Η.12 1152b33-1153a6). -/
inductive NatureCondition where
  | replenishing
  | settled
  deriving DecidableEq, Fintype

/-- Pleasure of replenishing vs settled nature in Η.12 1153a2-3 order. -/
inductive PleasureState where
  | ofReplenishingNature
  | ofSettledNature
  deriving DecidableEq, Fintype

def PleasureState.condition : PleasureState → NatureCondition
  | .ofReplenishingNature => .replenishing
  | .ofSettledNature => .settled

/-- The Η.12 1152b33-1153a15 division of pleasure states by condition of nature. -/
-- ethica:begin pleasureState
def pleasureState : NatureCondition → PleasureState
  | .replenishing => .ofReplenishingNature
  | .settled => .ofSettledNature
-- ethica:end pleasureState

/-- Whether incidentally pleasant (Η.12 1152b34-35, 1153a2-6). -/
-- ethica:begin pleasureStateIncidental
def PleasureState.incidental : PleasureState → Bool
  | .ofReplenishingNature => true
  | .ofSettledNature => false
-- ethica:end pleasureStateIncidental

/-- Whether taking pleasure even in contraries such as sharp and bitter things (Η.12 1153a2-5). -/
-- ethica:begin pleasureStateEnjoysContraries
def PleasureState.enjoysContraries : PleasureState → Bool
  | .ofReplenishingNature => true
  | .ofSettledNature => false
-- ethica:end pleasureStateEnjoysContraries

/-- Whether occurring when nature is settled and without need (Η.12 1152b36-1153a3). -/
-- ethica:begin pleasureStateUnneedyNature
def PleasureState.unneedyNature : PleasureState → Bool
  | .ofReplenishingNature => false
  | .ofSettledNature => true
-- ethica:end pleasureStateUnneedyNature

/-- Pleasures of replenishing vs settled nature biject with `NatureCondition`, contrasting
incidental restoration enjoying even contraries against settled unneedy nature
(Η.12 1152b33-1153a15). -/
theorem pleasure_state_division :
    (∀ c, (pleasureState c).condition = c) ∧
      (∀ p, pleasureState p.condition = p) ∧
      Fintype.card PleasureState = 2 ∧
      pleasureState .replenishing = .ofReplenishingNature ∧
      pleasureState .settled = .ofSettledNature ∧
      (∀ p : PleasureState, p.incidental = true ↔ p = .ofReplenishingNature) ∧
      (∀ p : PleasureState, p.enjoysContraries = p.incidental) ∧
      (∀ p : PleasureState, p.unneedyNature = !p.incidental) := by
  decide

/-! ### Unqualified vs impeding badness of pain (Η.13 1153b1-4) -/

/-- Mode in which pain is bad and avoidable (Η.13 1153b1-4). -/
inductive PainMode where
  | unqualified
  | impedingInWay
  deriving DecidableEq, Fintype

/-- Kinds of badness of pain in Η.13 1153b1-2 order. -/
inductive PainBadness where
  | unqualifiedBad
  | impedingInWay
  deriving DecidableEq, Fintype

def PainBadness.mode : PainBadness → PainMode
  | .unqualifiedBad => .unqualified
  | .impedingInWay => .impedingInWay

/-- The Η.13 1153b1-4 division of pain's badness. -/
-- ethica:begin painBadness
def painBadness : PainMode → PainBadness
  | .unqualified => .unqualifiedBad
  | .impedingInWay => .impedingInWay
-- ethica:end painBadness

/-- Whether bad and avoidable: both kinds of pain (Η.13 1153b1). -/
-- ethica:begin painBadnessBadAndAvoidable
def PainBadness.badAndAvoidable : PainBadness → Bool
  | .unqualifiedBad => true
  | .impedingInWay => true
-- ethica:end painBadnessBadAndAvoidable

/-- Whether unqualifiedly bad (Η.13 1153b1-2). -/
-- ethica:begin painBadnessUnqualifiedBad
def PainBadness.isUnqualifiedBad : PainBadness → Bool
  | .unqualifiedBad => true
  | .impedingInWay => false
-- ethica:end painBadnessUnqualifiedBad

/-- Whether bad by impeding in some respect (Η.13 1153b2). -/
-- ethica:begin painBadnessImpedingInWay
def PainBadness.isImpedingInWay : PainBadness → Bool
  | .unqualifiedBad => false
  | .impedingInWay => true
-- ethica:end painBadnessImpedingInWay

/-- Unqualified and impeding pain biject with `PainMode`, are both bad and avoidable, and
partition unqualified badness from impeding in a respect (Η.13 1153b1-4). -/
theorem pain_badness_division :
    (∀ m, (painBadness m).mode = m) ∧
      (∀ b, painBadness b.mode = b) ∧
      Fintype.card PainBadness = 2 ∧
      painBadness .unqualified = .unqualifiedBad ∧
      painBadness .impedingInWay = .impedingInWay ∧
      (∀ b : PainBadness, b.badAndAvoidable = true) ∧
      (∀ b : PainBadness, b.isUnqualifiedBad = true ↔ b = .unqualifiedBad) ∧
      (∀ b : PainBadness, b.isImpedingInWay = !b.isUnqualifiedBad) := by
  decide

/-! ### Happiness vs good fortune (Η.13 1153b14-25) -/

/-- Ordering toward fortune and the end separating happiness from good fortune (Η.13 1153b16-25). -/
inductive FortuneRelation where
  | theEndItself
  | boundedByHappiness
  deriving DecidableEq, Fintype

/-- Happiness vs good fortune in Η.13 1153b16-25 order. -/
inductive HappinessOrGoodFortune where
  | happiness
  | goodFortune
  deriving DecidableEq, Fintype

def HappinessOrGoodFortune.relation : HappinessOrGoodFortune → FortuneRelation
  | .happiness => .theEndItself
  | .goodFortune => .boundedByHappiness

/-- The Η.13 1153b14-25 division separating happiness from good fortune. -/
-- ethica:begin happinessOrGoodFortune
def happinessOrGoodFortune : FortuneRelation → HappinessOrGoodFortune
  | .theEndItself => .happiness
  | .boundedByHappiness => .goodFortune
-- ethica:end happinessOrGoodFortune

/-- Whether among complete things (Η.13 1153b16-17, 1153b21-25). -/
-- ethica:begin happinessOrGoodFortuneComplete
def HappinessOrGoodFortune.complete : HappinessOrGoodFortune → Bool
  | .happiness => true
  | .goodFortune => false
-- ethica:end happinessOrGoodFortuneComplete

/-- Whether impeding when in excess (Η.13 1153b23-24). -/
-- ethica:begin happinessOrGoodFortuneImpedingInExcess
def HappinessOrGoodFortune.impedingInExcess : HappinessOrGoodFortune → Bool
  | .happiness => false
  | .goodFortune => true
-- ethica:end happinessOrGoodFortuneImpedingInExcess

/-- Whether taking its limit from happiness (Η.13 1153b24-25). -/
-- ethica:begin happinessOrGoodFortuneBoundedByHappiness
def HappinessOrGoodFortune.boundedByHappiness : HappinessOrGoodFortune → Bool
  | .happiness => false
  | .goodFortune => true
-- ethica:end happinessOrGoodFortuneBoundedByHappiness

/-- Happiness and good fortune biject with `FortuneRelation`, separating complete happiness from
good fortune that impedes in excess and is bounded by happiness (Η.13 1153b14-25). -/
theorem happiness_or_good_fortune_division :
    (∀ r, (happinessOrGoodFortune r).relation = r) ∧
      (∀ h, happinessOrGoodFortune h.relation = h) ∧
      Fintype.card HappinessOrGoodFortune = 2 ∧
      happinessOrGoodFortune .theEndItself = .happiness ∧
      happinessOrGoodFortune .boundedByHappiness = .goodFortune ∧
      (∀ h : HappinessOrGoodFortune, h.complete = true ↔ h = .happiness) ∧
      (∀ h : HappinessOrGoodFortune, h.impedingInExcess = !h.complete) ∧
      (∀ h : HappinessOrGoodFortune, h.boundedByHappiness = !h.complete) := by
  decide

/-! ### Natural painless vs incidental remedial pleasure (Η.14 1154b15-20) -/

/-- Relation to pain and nature distinguishing natural from incidental pleasure (Η.14 1154b15-20). -/
inductive PainRelation where
  | producesActionOfNature
  | remedial
  deriving DecidableEq, Fintype

/-- Natural vs incidental pleasure in Η.14 1154b15-20 order. -/
inductive PleasureMode where
  | naturalPleasure
  | incidentalPleasure
  deriving DecidableEq, Fintype

def PleasureMode.relation : PleasureMode → PainRelation
  | .naturalPleasure => .producesActionOfNature
  | .incidentalPleasure => .remedial

/-- The Η.14 1154b15-20 division of natural vs incidental remedial pleasure. -/
-- ethica:begin pleasureMode
def pleasureMode : PainRelation → PleasureMode
  | .producesActionOfNature => .naturalPleasure
  | .remedial => .incidentalPleasure
-- ethica:end pleasureMode

/-- Whether among naturally pleasant things and not incidentally (Η.14 1154b16-20). -/
-- ethica:begin pleasureModeNaturalNotIncidental
def PleasureMode.naturalNotIncidental : PleasureMode → Bool
  | .naturalPleasure => true
  | .incidentalPleasure => false
-- ethica:end pleasureModeNaturalNotIncidental

/-- Whether incidentally pleasant as remedial (Η.14 1154b17-19). -/
-- ethica:begin pleasureModeRemedial
def PleasureMode.remedial : PleasureMode → Bool
  | .naturalPleasure => false
  | .incidentalPleasure => true
-- ethica:end pleasureModeRemedial

/-- Whether Η.14 1154b15-17 pronounces having no excess (`some true` on natural painless
pleasure; `none` on incidental remedies in 1154b15-20). -/
-- ethica:begin pleasureModeHasNoExcess
def PleasureMode.hasNoExcess : PleasureMode → Option Bool
  | .naturalPleasure => some true
  | .incidentalPleasure => none
-- ethica:end pleasureModeHasNoExcess

/-- Natural and incidental pleasures biject with `PainRelation`, contrasting natural painless
pleasure without excess against incidental remedies (Η.14 1154b15-20). -/
theorem pleasure_mode_division :
    (∀ r, (pleasureMode r).relation = r) ∧
      (∀ m, pleasureMode m.relation = m) ∧
      Fintype.card PleasureMode = 2 ∧
      pleasureMode .producesActionOfNature = .naturalPleasure ∧
      pleasureMode .remedial = .incidentalPleasure ∧
      (∀ m : PleasureMode, m.naturalNotIncidental = true ↔ m = .naturalPleasure) ∧
      (∀ m : PleasureMode, m.remedial = !m.naturalNotIncidental) ∧
      PleasureMode.naturalPleasure.hasNoExcess = some true ∧
      PleasureMode.incidentalPleasure.hasNoExcess = none := by
  decide

/-! ### Composite vs simple pleased nature (Η.14 1154b20-31) -/

/-- Composition of a pleased nature: composite/perishable vs one and simple (Η.14 1154b20-31). -/
inductive NatureComposition where
  | hasAnotherElement
  | oneAndSimple
  deriving DecidableEq, Fintype

/-- Composite vs simple pleased nature in Η.14 1154b20-26 order. -/
inductive PleasedNature where
  | notSimple
  | simple
  deriving DecidableEq, Fintype

def PleasedNature.composition : PleasedNature → NatureComposition
  | .notSimple => .hasAnotherElement
  | .simple => .oneAndSimple

/-- The Η.14 1154b20-31 division of composite vs simple pleased nature. -/
-- ethica:begin pleasedNature
def pleasedNature : NatureComposition → PleasedNature
  | .hasAnotherElement => .notSimple
  | .oneAndSimple => .simple
-- ethica:end pleasedNature

/-- Whether the same thing is always pleasant (Η.14 1154b20-26). -/
-- ethica:begin pleasedNatureSameAlwaysPleasant
def PleasedNature.sameAlwaysPleasant : PleasedNature → Bool
  | .notSimple => false
  | .simple => true
-- ethica:end pleasedNatureSameAlwaysPleasant

/-- Whether needing change (Η.14 1154b28-31). -/
-- ethica:begin pleasedNatureNeedsChange
def PleasedNature.needsChange : PleasedNature → Bool
  | .notSimple => true
  | .simple => false
-- ethica:end pleasedNatureNeedsChange

/-- Whether always enjoying one simple pleasure (Η.14 1154b24-26). -/
-- ethica:begin pleasedNatureSingleSimplePleasure
def PleasedNature.singleSimplePleasure : PleasedNature → Bool
  | .notSimple => false
  | .simple => true
-- ethica:end pleasedNatureSingleSimplePleasure

/-- Composite and simple pleased natures biject with `NatureComposition`, opposing perishable
change-needing nature against simple divine nature always enjoying one simple pleasure
(Η.14 1154b20-31). -/
theorem pleased_nature_division :
    (∀ c, (pleasedNature c).composition = c) ∧
      (∀ n, pleasedNature n.composition = n) ∧
      Fintype.card PleasedNature = 2 ∧
      pleasedNature .hasAnotherElement = .notSimple ∧
      pleasedNature .oneAndSimple = .simple ∧
      (∀ n : PleasedNature, n.sameAlwaysPleasant = true ↔ n = .simple) ∧
      (∀ n : PleasedNature, n.needsChange = !n.sameAlwaysPleasant) ∧
      (∀ n : PleasedNature, n.singleSimplePleasure = n.sameAlwaysPleasant) := by
  decide

/-! ### Kinds of syllogism (Τοπ. Α.1) -/

/-- Principle and mode of each kind of syllogism (Τοπ. Α.1). -/
inductive SyllogismPrinciple where
  | trueAndPrimary
  | reputable
  | seemingReputable
  | seemingSyllogism
  | properNotTrue
  deriving DecidableEq, Fintype

/-- The five kinds of syllogism in Τοπ. Α.1 order. -/
inductive SyllogismKind where
  | demonstration
  | dialectical
  | eristicSyllogism
  | seemingEristic
  | paralogism
  deriving DecidableEq, Fintype

def SyllogismKind.principle : SyllogismKind → SyllogismPrinciple
  | .demonstration => .trueAndPrimary
  | .dialectical => .reputable
  | .eristicSyllogism => .seemingReputable
  | .seemingEristic => .seemingSyllogism
  | .paralogism => .properNotTrue

/-- The Τοπ. Α.1 division of syllogism kinds. -/
-- ethica:begin syllogismKind
def syllogismKind : SyllogismPrinciple → SyllogismKind
  | .trueAndPrimary => .demonstration
  | .reputable => .dialectical
  | .seemingReputable => .eristicSyllogism
  | .seemingSyllogism => .seemingEristic
  | .properNotTrue => .paralogism
-- ethica:end syllogismKind

/-- Whether a genuine syllogism (Τοπ. Α.1). -/
-- ethica:begin syllogismKindIsSyllogism
def SyllogismKind.isSyllogism : SyllogismKind → Bool
  | .demonstration => true
  | .dialectical => true
  | .eristicSyllogism => true
  | .seemingEristic => false
  | .paralogism => true
-- ethica:end syllogismKindIsSyllogism

/-- Whether eristic (Τοπ. Α.1). -/
-- ethica:begin syllogismKindIsEristic
def SyllogismKind.isEristic : SyllogismKind → Bool
  | .demonstration => false
  | .dialectical => false
  | .eristicSyllogism => true
  | .seemingEristic => true
  | .paralogism => false
-- ethica:end syllogismKindIsEristic

/-- The five kinds of syllogism biject with `SyllogismPrinciple`, with only `seemingEristic`
failing to be a genuine syllogism (Τοπ. Α.1). -/
theorem syllogism_kind_division :
    (∀ p, (syllogismKind p).principle = p) ∧
      (∀ k, syllogismKind k.principle = k) ∧
      Fintype.card SyllogismKind = 5 ∧
      (∀ k : SyllogismKind, k.isSyllogism = false ↔ k = .seemingEristic) ∧
      (∀ k : SyllogismKind,
        k.isEristic = true ↔ k = .eristicSyllogism ∨ k = .seemingEristic) := by
  decide

/-! ### Uses of dialectic (Τοπ. Α.2) -/

/-- Work of each use of dialectic (Τοπ. Α.2). -/
inductive DialecticUseWork where
  | attackMoreEasily
  | fromOwnViews
  | aporiaBothSidesAndPrinciples
  deriving DecidableEq, Fintype

/-- The three uses of dialectic in Τοπ. Α.2 order. -/
inductive DialecticUse where
  | training
  | encounters
  | philosophicalSciences
  deriving DecidableEq, Fintype

def DialecticUse.work : DialecticUse → DialecticUseWork
  | .training => .attackMoreEasily
  | .encounters => .fromOwnViews
  | .philosophicalSciences => .aporiaBothSidesAndPrinciples

/-- The Τοπ. Α.2 division of the three uses of dialectic. -/
-- ethica:begin dialecticUse
def dialecticUse : DialecticUseWork → DialecticUse
  | .attackMoreEasily => .training
  | .fromOwnViews => .encounters
  | .aporiaBothSidesAndPrinciples => .philosophicalSciences
-- ethica:end dialecticUse

/-- Whether providing a path to the principles of all methods (Τοπ. Α.2). -/
-- ethica:begin dialecticUseHasPathToPrinciples
def DialecticUse.hasPathToPrinciples : DialecticUse → Bool
  | .training => false
  | .encounters => false
  | .philosophicalSciences => true
-- ethica:end dialecticUseHasPathToPrinciples

/-- The three uses of dialectic biject with `DialecticUseWork`, with only `philosophicalSciences`
providing a path to the principles of all methods (Τοπ. Α.2). -/
theorem dialectic_use_division :
    (∀ w, (dialecticUse w).work = w) ∧
      (∀ u, dialecticUse u.work = u) ∧
      Fintype.card DialecticUse = 3 ∧
      (∀ u : DialecticUse, u.hasPathToPrinciples = true ↔ u = .philosophicalSciences) := by
  decide

/-! ### Sameness in number, species, and genus (Τοπ. Α.7) -/

/-- Grounds of each mode of sameness (Τοπ. Α.7). -/
inductive SamenessMode where
  | oneThing
  | sameSpecies
  | sameGenus
  deriving DecidableEq, Fintype

/-- The three kinds of sameness in Τοπ. Α.7 order. -/
inductive SamenessKind where
  | inNumber
  | inSpecies
  | inGenus
  deriving DecidableEq, Fintype

def SamenessKind.mode : SamenessKind → SamenessMode
  | .inNumber => .oneThing
  | .inSpecies => .sameSpecies
  | .inGenus => .sameGenus

/-- The Τοπ. Α.7 division of sameness. -/
-- ethica:begin samenessKind
def samenessKind : SamenessMode → SamenessKind
  | .oneThing => .inNumber
  | .sameSpecies => .inSpecies
  | .sameGenus => .inGenus
-- ethica:end samenessKind

/-- Whether most agreed upon by all as sameness (Τοπ. Α.7). -/
-- ethica:begin samenessKindMostAgreed
def SamenessKind.mostAgreed : SamenessKind → Bool
  | .inNumber => true
  | .inSpecies => false
  | .inGenus => false
-- ethica:end samenessKindMostAgreed

/-- The three kinds of sameness biject with `SamenessMode`, with numerical sameness uniquely most
agreed upon (Τοπ. Α.7). -/
theorem sameness_kind_division :
    (∀ m, (samenessKind m).mode = m) ∧
      (∀ k, samenessKind k.mode = k) ∧
      Fintype.card SamenessKind = 3 ∧
      (∀ k : SamenessKind, k.mostAgreed = true ↔ k = .inNumber) := by
  decide

/-! ### Renderings of numerical sameness (Τοπ. Α.7) -/

/-- Primacy rank of numerical sameness renderings (Τοπ. Α.7). -/
inductive RenderingRank where
  | primaryAndMostProper
  | second
  | third
  deriving DecidableEq, Fintype

/-- The three ways numerical sameness is rendered in Τοπ. Α.7 order. -/
inductive NumericalSamenessRendering where
  | byNameOrDefinition
  | byProperty
  | byAccident
  deriving DecidableEq, Fintype

def NumericalSamenessRendering.rank : NumericalSamenessRendering → RenderingRank
  | .byNameOrDefinition => .primaryAndMostProper
  | .byProperty => .second
  | .byAccident => .third

/-- The Τοπ. Α.7 division of numerical sameness renderings. -/
-- ethica:begin numericalSamenessRendering
def numericalSamenessRendering : RenderingRank → NumericalSamenessRendering
  | .primaryAndMostProper => .byNameOrDefinition
  | .second => .byProperty
  | .third => .byAccident
-- ethica:end numericalSamenessRendering

/-- Strict primacy order on numerical sameness renderings (Τοπ. Α.7). -/
-- ethica:begin numericalSamenessMoreProper
def NumericalSamenessRendering.moreProper : NumericalSamenessRendering → NumericalSamenessRendering → Bool
  | .byNameOrDefinition, .byNameOrDefinition => false
  | .byNameOrDefinition, .byProperty => true
  | .byNameOrDefinition, .byAccident => true
  | .byProperty, .byNameOrDefinition => false
  | .byProperty, .byProperty => false
  | .byProperty, .byAccident => true
  | .byAccident, .byNameOrDefinition => false
  | .byAccident, .byProperty => false
  | .byAccident, .byAccident => false
-- ethica:end numericalSamenessMoreProper

/-- The three renderings of numerical sameness biject with `RenderingRank` and carry a strict total
order of primacy (Τοπ. Α.7). -/
theorem numerical_sameness_rendering_division :
    (∀ r, (numericalSamenessRendering r).rank = r) ∧
      (∀ x, numericalSamenessRendering x.rank = x) ∧
      Fintype.card NumericalSamenessRendering = 3 ∧
      (∀ x : NumericalSamenessRendering, x.moreProper x = false) ∧
      (∀ x y : NumericalSamenessRendering, x.moreProper y = true → y.moreProper x = false) ∧
      (∀ x y z : NumericalSamenessRendering,
        x.moreProper y = true → y.moreProper z = true → x.moreProper z = true) ∧
      (∀ x y : NumericalSamenessRendering,
        x ≠ y → x.moreProper y = true ∨ y.moreProper x = true) := by
  decide

/-! ### The ten genera of categories and their signification (Τοπ. Α.9) -/

/-- The ten genera of categories in Τοπ. Α.9 order (a catalogue without invented differentiae). -/
inductive CategoryGenus where
  | whatItIs
  | quantity
  | quality
  | relative
  | wherePlace
  | whenTime
  | position
  | having
  | doing
  | beingAffected
  deriving DecidableEq, Fintype

/-- All ten category genera in Τοπ. Α.9 order. -/
-- ethica:begin allCategoryGenera
def allCategoryGenera : List CategoryGenus :=
  [ .whatItIs
  , .quantity
  , .quality
  , .relative
  , .wherePlace
  , .whenTime
  , .position
  , .having
  , .doing
  , .beingAffected
  ]
-- ethica:end allCategoryGenera

/-- The ten category genera list has length 10, no duplicates, and exhausts `CategoryGenus`
(Τοπ. Α.9). -/
theorem category_genus_catalogue :
    allCategoryGenera.length = 10 ∧
      allCategoryGenera.Nodup ∧
      Fintype.card CategoryGenus = 10 := by
  decide

/-- Relation of predicate to subject in Τοπ. Α.9. -/
inductive PredicationRelation where
  | selfOrGenusOfSelf
  | ofAnother
  deriving DecidableEq, Fintype

/-- Signification of predication as what-it-is vs another category (Τοπ. Α.9). -/
inductive CategorySignification where
  | signifiesWhatItIs
  | signifiesOtherCategory
  deriving DecidableEq, Fintype

def CategorySignification.relation : CategorySignification → PredicationRelation
  | .signifiesWhatItIs => .selfOrGenusOfSelf
  | .signifiesOtherCategory => .ofAnother

/-- The Τοπ. Α.9 division of category signification. -/
-- ethica:begin categorySignification
def categorySignification : PredicationRelation → CategorySignification
  | .selfOrGenusOfSelf => .signifiesWhatItIs
  | .ofAnother => .signifiesOtherCategory
-- ethica:end categorySignification

/-- Whether signifying what a thing is (Τοπ. Α.9). -/
-- ethica:begin categorySignificationIsWhatItIs
def CategorySignification.isWhatItIs : CategorySignification → Bool
  | .signifiesWhatItIs => true
  | .signifiesOtherCategory => false
-- ethica:end categorySignificationIsWhatItIs

/-- Category signification bijects with `PredicationRelation`, signifying what-it-is iff a term or
its genus is predicated of itself (Τοπ. Α.9). -/
theorem category_signification_division :
    (∀ r, (categorySignification r).relation = r) ∧
      (∀ s, categorySignification s.relation = s) ∧
      Fintype.card CategorySignification = 2 ∧
      (∀ s : CategorySignification, s.isWhatItIs = true ↔ s = .signifiesWhatItIs) := by
  decide

/-! ### Dialectical problem aims (Τοπ. Α.11) -/

/-- Need served by each dialectical problem (Τοπ. Α.11). -/
inductive ProblemNeed where
  | itselfForChoice
  | itselfForKnowledge
  | forAnother
  deriving DecidableEq, Fintype

/-- The three aims of a dialectical problem in Τοπ. Α.11 order. -/
inductive ProblemAim where
  | forChoiceAndAvoidance
  | forTruthAndKnowledge
  | auxiliaryForAnother
  deriving DecidableEq, Fintype

def ProblemAim.need : ProblemAim → ProblemNeed
  | .forChoiceAndAvoidance => .itselfForChoice
  | .forTruthAndKnowledge => .itselfForKnowledge
  | .auxiliaryForAnother => .forAnother

/-- The Τοπ. Α.11 division of dialectical problem aims. -/
-- ethica:begin problemAim
def problemAim : ProblemNeed → ProblemAim
  | .itselfForChoice => .forChoiceAndAvoidance
  | .itselfForKnowledge => .forTruthAndKnowledge
  | .forAnother => .auxiliaryForAnother
-- ethica:end problemAim

/-- Whether pursued for itself rather than as auxiliary for another (Τοπ. Α.11). -/
-- ethica:begin problemAimInItself
def ProblemAim.inItself : ProblemAim → Bool
  | .forChoiceAndAvoidance => true
  | .forTruthAndKnowledge => true
  | .auxiliaryForAnother => false
-- ethica:end problemAimInItself

/-- Dialectical problem aims biject with `ProblemNeed`, separating ends in themselves from
auxiliary problems (Τοπ. Α.11). -/
theorem problem_aim_division :
    (∀ n, (problemAim n).need = n) ∧
      (∀ a, problemAim a.need = a) ∧
      Fintype.card ProblemAim = 3 ∧
      (∀ a : ProblemAim, a.inItself = false ↔ a = .auxiliaryForAnother) := by
  decide

/-! ### Kinds of dialectical thesis (Τοπ. Α.11) -/

/-- Grounds on which a dialectical thesis merits attention (Τοπ. Α.11). -/
inductive ThesisGround where
  | throughNotablePhilosopher
  | throughHavingArgument
  deriving DecidableEq, Fintype

/-- The two kinds of dialectical thesis in Τοπ. Α.11 order. -/
inductive ThesisKind where
  | paradoxOfNotable
  | argumentContraryToViews
  deriving DecidableEq, Fintype

def ThesisKind.ground : ThesisKind → ThesisGround
  | .paradoxOfNotable => .throughNotablePhilosopher
  | .argumentContraryToViews => .throughHavingArgument

/-- The Τοπ. Α.11 division of dialectical thesis kinds. -/
-- ethica:begin thesisKind
def thesisKind : ThesisGround → ThesisKind
  | .throughNotablePhilosopher => .paradoxOfNotable
  | .throughHavingArgument => .argumentContraryToViews
-- ethica:end thesisKind

/-- Every dialectical thesis is also a problem (Τοπ. Α.11). -/
-- ethica:begin thesisKindIsProblem
def ThesisKind.isProblem : ThesisKind → Bool
  | .paradoxOfNotable => true
  | .argumentContraryToViews => true
-- ethica:end thesisKindIsProblem

/-- Dialectical thesis kinds biject with `ThesisGround`, and every thesis is a problem
(Τοπ. Α.11). -/
theorem thesis_kind_division :
    (∀ g, (thesisKind g).ground = g) ∧
      (∀ t, thesisKind t.ground = t) ∧
      Fintype.card ThesisKind = 2 ∧
      (∀ t : ThesisKind, t.isProblem = true) := by
  decide

/-! ### Induction vs syllogism (Τοπ. Α.12) -/

/-- Approach of each kind of dialectical argument (Τοπ. Α.12). -/
inductive ArgumentApproach where
  | particularsToUniversal
  | fromPremisesByNecessity
  deriving DecidableEq, Fintype

/-- The two kinds of dialectical argument in Τοπ. Α.12 order. -/
inductive DialecticalArgumentKind where
  | induction
  | syllogism
  deriving DecidableEq, Fintype

def DialecticalArgumentKind.approach : DialecticalArgumentKind → ArgumentApproach
  | .induction => .particularsToUniversal
  | .syllogism => .fromPremisesByNecessity

/-- The Τοπ. Α.12 division of dialectical argument kinds. -/
-- ethica:begin dialecticalArgumentKind
def dialecticalArgumentKind : ArgumentApproach → DialecticalArgumentKind
  | .particularsToUniversal => .induction
  | .fromPremisesByNecessity => .syllogism
-- ethica:end dialecticalArgumentKind

/-- Whether more persuasive, clearer, and more familiar to the many (Τοπ. Α.12). -/
-- ethica:begin dialecticalArgumentMorePersuasive
def DialecticalArgumentKind.morePersuasiveAndClear : DialecticalArgumentKind → Bool
  | .induction => true
  | .syllogism => false
-- ethica:end dialecticalArgumentMorePersuasive

/-- Whether more compelling and effective against contentious speakers (Τοπ. Α.12). -/
-- ethica:begin dialecticalArgumentMoreCompelling
def DialecticalArgumentKind.moreCompelling : DialecticalArgumentKind → Bool
  | .induction => false
  | .syllogism => true
-- ethica:end dialecticalArgumentMoreCompelling

/-- Dialectical argument kinds biject with `ArgumentApproach`, opposing induction's persuasiveness
against syllogism's compelling force (Τοπ. Α.12). -/
theorem dialectical_argument_kind_division :
    (∀ a, (dialecticalArgumentKind a).approach = a) ∧
      (∀ k, dialecticalArgumentKind k.approach = k) ∧
      Fintype.card DialecticalArgumentKind = 2 ∧
      (∀ k : DialecticalArgumentKind, k.morePersuasiveAndClear = true ↔ k = .induction) ∧
      (∀ k : DialecticalArgumentKind, k.moreCompelling = !k.morePersuasiveAndClear) := by
  decide

/-! ### The four dialectical tools (Τοπ. Α.13, Α.18) -/

/-- Work performed by each dialectical tool (Τοπ. Α.13). -/
inductive DialecticToolWork where
  | securingPropositions
  | distinguishingSenses
  | findingDifferences
  | consideringLikeness
  deriving DecidableEq, Fintype

/-- The four dialectical tools in Τοπ. Α.13 order. -/
inductive DialecticTool where
  | securePropositions
  | distinguishSenses
  | findDifferences
  | considerLikeness
  deriving DecidableEq, Fintype

def DialecticTool.work : DialecticTool → DialecticToolWork
  | .securePropositions => .securingPropositions
  | .distinguishSenses => .distinguishingSenses
  | .findDifferences => .findingDifferences
  | .considerLikeness => .consideringLikeness

/-- The Τοπ. Α.13 division of the four dialectical tools. -/
-- ethica:begin dialecticTool
def dialecticTool : DialecticToolWork → DialecticTool
  | .securingPropositions => .securePropositions
  | .distinguishingSenses => .distinguishSenses
  | .findingDifferences => .findDifferences
  | .consideringLikeness => .considerLikeness
-- ethica:end dialecticTool

/-- Each of the four tools provides a proposition (Τοπ. Α.13). -/
-- ethica:begin dialecticToolSuppliesProposition
def DialecticTool.suppliesProposition : DialecticTool → Bool
  | .securePropositions => true
  | .distinguishSenses => true
  | .findDifferences => true
  | .considerLikeness => true
-- ethica:end dialecticToolSuppliesProposition

/-- The four dialectical tools biject with `DialecticToolWork`, and every tool supplies a
proposition (Τοπ. Α.13). -/
theorem dialectic_tool_division :
    (∀ w, (dialecticTool w).work = w) ∧
      (∀ t, dialecticTool t.work = t) ∧
      Fintype.card DialecticTool = 4 ∧
      (∀ t : DialecticTool, t.suppliesProposition = true) := by
  decide

/-! ### Parts of dialectical propositions and problems (Τοπ. Α.14) -/

/-- Aristotle's three paradigm examples identifying proposition parts inductively (Τοπ. Α.14). -/
inductive PropositionParadigm where
  | parentsOrLaws
  | eternityOfCosmos
  | sameScienceOfContraries
  deriving DecidableEq, Fintype

/-- The three parts of propositions and problems in Τοπ. Α.14 order. -/
inductive PropositionPart where
  | ethical
  | physical
  | logical
  deriving DecidableEq, Fintype

def PropositionPart.paradigm : PropositionPart → PropositionParadigm
  | .ethical => .parentsOrLaws
  | .physical => .eternityOfCosmos
  | .logical => .sameScienceOfContraries

/-- The Τοπ. Α.14 division of propositions and problems into ethical, physical, and logical. -/
-- ethica:begin propositionPart
def propositionPart : PropositionParadigm → PropositionPart
  | .parentsOrLaws => .ethical
  | .eternityOfCosmos => .physical
  | .sameScienceOfContraries => .logical
-- ethica:end propositionPart

/-- The three parts of dialectical propositions biject with Aristotle's paradigm examples
(Τοπ. Α.14). -/
theorem proposition_part_division :
    (∀ p, (propositionPart p).paradigm = p) ∧
      (∀ x, propositionPart x.paradigm = x) ∧
      Fintype.card PropositionPart = 3 := by
  decide

/-! ### Philosophical vs dialectical treatment mode (Τοπ. Α.14) -/

/-- Goal determining the mode of treatment (Τοπ. Α.14). -/
inductive TreatmentGoal where
  | philosophy
  | dialectic
  deriving DecidableEq, Fintype

/-- Mode of treating propositions: according to truth vs relative to opinion (Τοπ. Α.14). -/
inductive TreatmentMode where
  | accordingToTruth
  | relativeToOpinion
  deriving DecidableEq, Fintype

def TreatmentMode.goal : TreatmentMode → TreatmentGoal
  | .accordingToTruth => .philosophy
  | .relativeToOpinion => .dialectic

/-- The Τοπ. Α.14 division of philosophical vs dialectical treatment. -/
-- ethica:begin treatmentMode
def treatmentMode : TreatmentGoal → TreatmentMode
  | .philosophy => .accordingToTruth
  | .dialectic => .relativeToOpinion
-- ethica:end treatmentMode

/-- Whether treating propositions according to truth (Τοπ. Α.14). -/
-- ethica:begin treatmentModeIsAccordingToTruth
def TreatmentMode.isAccordingToTruth : TreatmentMode → Bool
  | .accordingToTruth => true
  | .relativeToOpinion => false
-- ethica:end treatmentModeIsAccordingToTruth

/-- Modes of treatment biject with `TreatmentGoal`, opposing truth-directed philosophy against
opinion-directed dialectic (Τοπ. Α.14). -/
theorem treatment_mode_division :
    (∀ g, (treatmentMode g).goal = g) ∧
      (∀ m, treatmentMode m.goal = m) ∧
      Fintype.card TreatmentMode = 2 ∧
      (∀ m : TreatmentMode, m.isAccordingToTruth = true ↔ m = .accordingToTruth) := by
  decide

/-! ### Considering differences (Τοπ. Α.16) -/

/-- Distance between genera when examining differences (Τοπ. Α.16). -/
inductive GeneraDistance where
  | inSameGenus
  | notTooFarApart
  deriving DecidableEq, Fintype

/-- Where differences are to be examined in Τοπ. Α.16 order. -/
inductive DifferenceInquiry where
  | withinGenera
  | acrossNotTooDistant
  deriving DecidableEq, Fintype

def DifferenceInquiry.distance : DifferenceInquiry → GeneraDistance
  | .withinGenera => .inSameGenus
  | .acrossNotTooDistant => .notTooFarApart

/-- The Τοπ. Α.16 division of difference inquiry. -/
-- ethica:begin differenceInquiry
def differenceInquiry : GeneraDistance → DifferenceInquiry
  | .inSameGenus => .withinGenera
  | .notTooFarApart => .acrossNotTooDistant
-- ethica:end differenceInquiry

/-- Whether examining differences within the same genus (Τοπ. Α.16). -/
-- ethica:begin differenceInquiryInSameGenus
def DifferenceInquiry.inSameGenus : DifferenceInquiry → Bool
  | .withinGenera => true
  | .acrossNotTooDistant => false
-- ethica:end differenceInquiryInSameGenus

/-- Difference inquiry bijects with `GeneraDistance`, separating intra-genus comparison from
closely related genera (Τοπ. Α.16). -/
theorem difference_inquiry_division :
    (∀ d, (differenceInquiry d).distance = d) ∧
      (∀ i, differenceInquiry i.distance = i) ∧
      Fintype.card DifferenceInquiry = 2 ∧
      (∀ i : DifferenceInquiry, i.inSameGenus = true ↔ i = .withinGenera) := by
  decide

/-! ### Considering likeness (Τοπ. Α.17) -/

/-- Mode of likeness examined in Τοπ. Α.17. -/
inductive LikenessMode where
  | byAnalogy
  | commonAttribute
  deriving DecidableEq, Fintype

/-- Where likeness is to be examined in Τοπ. Α.17 order. -/
inductive LikenessInquiry where
  | inDifferentGenera
  | inSameGenus
  deriving DecidableEq, Fintype

def LikenessInquiry.mode : LikenessInquiry → LikenessMode
  | .inDifferentGenera => .byAnalogy
  | .inSameGenus => .commonAttribute

/-- The Τοπ. Α.17 division of likeness inquiry. -/
-- ethica:begin likenessInquiry
def likenessInquiry : LikenessMode → LikenessInquiry
  | .byAnalogy => .inDifferentGenera
  | .commonAttribute => .inSameGenus
-- ethica:end likenessInquiry

/-- Likeness inquiry bijects with `LikenessMode`, contrasting cross-genus analogy against common
attributes within the same genus (Τοπ. Α.17). -/
theorem likeness_inquiry_division :
    (∀ m, (likenessInquiry m).mode = m) ∧
      (∀ i, likenessInquiry i.mode = i) ∧
      Fintype.card LikenessInquiry = 2 := by
  decide

/-! ### Stochastic faculty completion (Τοπ. Α.3) -/

/-- Measure of mastery in stochastic arts such as dialectic, rhetoric, and medicine (Τοπ. Α.3). -/
inductive CompletionMeasure where
  | necessaryOutcome
  | allAvailableMeans
  deriving DecidableEq, Fintype

/-- Criterion of completing a stochastic faculty in Τοπ. Α.3 order. -/
inductive FacultyEnd where
  | succeedByEveryMeans
  | omitNoAvailableMeans
  deriving DecidableEq, Fintype

def FacultyEnd.measure : FacultyEnd → CompletionMeasure
  | .succeedByEveryMeans => .necessaryOutcome
  | .omitNoAvailableMeans => .allAvailableMeans

/-- The Τοπ. Α.3 division of stochastic faculty completion. -/
-- ethica:begin facultyEnd
def facultyEnd : CompletionMeasure → FacultyEnd
  | .necessaryOutcome => .succeedByEveryMeans
  | .allAvailableMeans => .omitNoAvailableMeans
-- ethica:end facultyEnd

/-- Whether sufficient for possessing the dialectical method completely (Τοπ. Α.3). -/
-- ethica:begin facultyEndSufficientForMethod
def FacultyEnd.sufficientForMethod : FacultyEnd → Bool
  | .succeedByEveryMeans => false
  | .omitNoAvailableMeans => true
-- ethica:end facultyEndSufficientForMethod

/-- Stochastic faculty completion bijects with `CompletionMeasure`, marking omitting none of the
available means as sufficient for dialectical mastery (Τοπ. Α.3). -/
theorem faculty_end_division :
    (∀ m, (facultyEnd m).measure = m) ∧
      (∀ e, facultyEnd e.measure = e) ∧
      Fintype.card FacultyEnd = 2 ∧
      (∀ e : FacultyEnd, e.sufficientForMethod = true ↔ e = .omitNoAvailableMeans) := by
  decide

/-! ### Universal vs per-genus dialectical method (Τοπ. Α.6) -/

/-- Scope of a dialectical method across the predicable genera (Τοπ. Α.6). -/
inductive MethodScope where
  | overAll
  | perDelimitedGenus
  deriving DecidableEq, Fintype

/-- Arrangement of dialectical method in Τοπ. Α.6 order. -/
inductive MethodOrder where
  | singleUniversal
  | properPerGenus
  deriving DecidableEq, Fintype

def MethodOrder.scope : MethodOrder → MethodScope
  | .singleUniversal => .overAll
  | .properPerGenus => .perDelimitedGenus

/-- The Τοπ. Α.6 division of universal vs per-genus method. -/
-- ethica:begin methodOrder
def methodOrder : MethodScope → MethodOrder
  | .overAll => .singleUniversal
  | .perDelimitedGenus => .properPerGenus
-- ethica:end methodOrder

/-- Whether proceeding through the inquiry from what belongs to each genus is easier (Τοπ. Α.6). -/
-- ethica:begin methodOrderEasierProceeding
def MethodOrder.easierProceeding : MethodOrder → Bool
  | .singleUniversal => false
  | .properPerGenus => true
-- ethica:end methodOrderEasierProceeding

/-- Method arrangement bijects with `MethodScope`, preferring a proper method per predicable genus
over a single obscure universal method (Τοπ. Α.6). -/
theorem method_order_division :
    (∀ s, (methodOrder s).scope = s) ∧
      (∀ o, methodOrder o.scope = o) ∧
      Fintype.card MethodOrder = 2 ∧
      (∀ o : MethodOrder, o.easierProceeding = true ↔ o = .properPerGenus) := by
  decide

/-! ### Excluded non-dialectical items (Τοπ. Α.10) -/

/-- Reason an item is excluded from dialectical propositions or problems (Τοπ. Α.10). -/
inductive RejectionReason where
  | nobodyWouldGrant
  | lacksAporia
  deriving DecidableEq, Fintype

/-- Items excluded from dialectical discussion in Τοπ. Α.10 order. -/
inductive NonDialecticalItem where
  | heldByNobody
  | obviousToAll
  deriving DecidableEq, Fintype

def NonDialecticalItem.reason : NonDialecticalItem → RejectionReason
  | .heldByNobody => .nobodyWouldGrant
  | .obviousToAll => .lacksAporia

/-- The Τοπ. Α.10 division of excluded non-dialectical items. -/
-- ethica:begin nonDialecticalItem
def nonDialecticalItem : RejectionReason → NonDialecticalItem
  | .nobodyWouldGrant => .heldByNobody
  | .lacksAporia => .obviousToAll
-- ethica:end nonDialecticalItem

/-- Whether excluded because it lacks aporia (Τοπ. Α.10). -/
-- ethica:begin nonDialecticalItemLacksAporia
def NonDialecticalItem.lacksAporia : NonDialecticalItem → Bool
  | .heldByNobody => false
  | .obviousToAll => true
-- ethica:end nonDialecticalItemLacksAporia

/-- Excluded non-dialectical items biject with `RejectionReason`, separating what nobody would grant
from what is obvious to all and lacks aporia (Τοπ. Α.10). -/
theorem non_dialectical_item_division :
    (∀ r, (nonDialecticalItem r).reason = r) ∧
      (∀ i, nonDialecticalItem i.reason = i) ∧
      Fintype.card NonDialecticalItem = 2 ∧
      (∀ i : NonDialecticalItem, i.lacksAporia = true ↔ i = .obviousToAll) := by
  decide

/-! ### Sources of dialectical propositions (Τοπ. Α.10) -/

/-- Source qualifying a proposition as dialectical (Τοπ. Α.10). -/
inductive PropositionSource where
  | directlyReputable
  | likenessToReputable
  | contradictionOfContraryReputable
  | discoveredCraft
  deriving DecidableEq, Fintype

/-- The four kinds of dialectical propositions in Τοπ. Α.10 order. -/
inductive DialecticalPropositionKind where
  | reputableNonParadoxical
  | likeReputable
  | contrariesByContradiction
  | craftOpinions
  deriving DecidableEq, Fintype

def DialecticalPropositionKind.source : DialecticalPropositionKind → PropositionSource
  | .reputableNonParadoxical => .directlyReputable
  | .likeReputable => .likenessToReputable
  | .contrariesByContradiction => .contradictionOfContraryReputable
  | .craftOpinions => .discoveredCraft

/-- The Τοπ. Α.10 division of dialectical proposition kinds. -/
-- ethica:begin dialecticalPropositionKind
def dialecticalPropositionKind : PropositionSource → DialecticalPropositionKind
  | .directlyReputable => .reputableNonParadoxical
  | .likenessToReputable => .likeReputable
  | .contradictionOfContraryReputable => .contrariesByContradiction
  | .discoveredCraft => .craftOpinions
-- ethica:end dialecticalPropositionKind

/-- The four kinds of dialectical propositions biject with `PropositionSource` (Τοπ. Α.10). -/
theorem dialectical_proposition_kind_division :
    (∀ s, (dialecticalPropositionKind s).source = s) ∧
      (∀ k, dialecticalPropositionKind k.source = k) ∧
      Fintype.card DialecticalPropositionKind = 4 := by
  decide

/-! ### Synonymy vs homonymy and tests for multiplicity (Τοπ. Α.15) -/

/-- Account corresponding to a shared name (Τοπ. Α.15). -/
inductive AccountUnderName where
  | sameAccount
  | differentAccount
  deriving DecidableEq, Fintype

/-- Synonymy vs homonymy under a shared name (Τοπ. Α.15). -/
inductive NameCommunity where
  | synonymous
  | homonymous
  deriving DecidableEq, Fintype

def NameCommunity.account : NameCommunity → AccountUnderName
  | .synonymous => .sameAccount
  | .homonymous => .differentAccount

/-- The Τοπ. Α.15 division of synonymy vs homonymy. -/
-- ethica:begin nameCommunity
def nameCommunity : AccountUnderName → NameCommunity
  | .sameAccount => .synonymous
  | .differentAccount => .homonymous
-- ethica:end nameCommunity

/-- Whether removing the peculiar subject leaves the same account (Τοπ. Α.15). -/
-- ethica:begin nameCommunityLeavesSameAccount
def NameCommunity.leavesSameAccount : NameCommunity → Bool
  | .synonymous => true
  | .homonymous => false
-- ethica:end nameCommunityLeavesSameAccount

/-- Whether every instance is comparable as more or equally (Τοπ. Α.15: every synonym is
comparable; homonyms are left open). -/
-- ethica:begin nameCommunityAllComparable
def NameCommunity.allComparable : NameCommunity → Option Bool
  | .synonymous => some true
  | .homonymous => none
-- ethica:end nameCommunityAllComparable

/-- Synonymy and homonymy biject with `AccountUnderName`, opposing residual-account identity and
pinning three-valued comparability for synonyms alone (Τοπ. Α.15). -/
theorem name_community_division :
    (∀ a, (nameCommunity a).account = a) ∧
      (∀ c, nameCommunity c.account = c) ∧
      Fintype.card NameCommunity = 2 ∧
      (∀ c : NameCommunity, c.leavesSameAccount = true ↔ c = .synonymous) ∧
      NameCommunity.synonymous.allComparable = some true ∧
      NameCommunity.homonymous.allComparable = none := by
  decide

/-- How a contrary disagrees across senses (Τοπ. Α.15). -/
inductive DisagreementMode where
  | differentNames
  | sameNameDifferentSpecies
  deriving DecidableEq, Fintype

/-- Modes of contrary disagreement revealing multiplicity in Τοπ. Α.15 order. -/
inductive ContraryDisagreement where
  | inName
  | inSpeciesOnly
  deriving DecidableEq, Fintype

def ContraryDisagreement.mode : ContraryDisagreement → DisagreementMode
  | .inName => .differentNames
  | .inSpeciesOnly => .sameNameDifferentSpecies

/-- The Τοπ. Α.15 division of contrary disagreement modes. -/
-- ethica:begin contraryDisagreement
def contraryDisagreement : DisagreementMode → ContraryDisagreement
  | .differentNames => .inName
  | .sameNameDifferentSpecies => .inSpeciesOnly
-- ethica:end contraryDisagreement

/-- Whether the contraries already disagree in name (Τοπ. Α.15). -/
-- ethica:begin contraryDisagreementDiffersInNames
def ContraryDisagreement.differsInNames : ContraryDisagreement → Bool
  | .inName => true
  | .inSpeciesOnly => false
-- ethica:end contraryDisagreementDiffersInNames

/-- Both forms of contrary disagreement establish that the term is said in many ways (Τοπ. Α.15). -/
-- ethica:begin contraryDisagreementShowsMultiplicity
def ContraryDisagreement.showsMultiplicity : ContraryDisagreement → Bool
  | .inName => true
  | .inSpeciesOnly => true
-- ethica:end contraryDisagreementShowsMultiplicity

/-- Contrary disagreement modes biject with `DisagreementMode`, and both establish multiplicity
(Τοπ. Α.15). -/
theorem contrary_disagreement_division :
    (∀ m, (contraryDisagreement m).mode = m) ∧
      (∀ d, contraryDisagreement d.mode = d) ∧
      Fintype.card ContraryDisagreement = 2 ∧
      (∀ d : ContraryDisagreement, d.differsInNames = true ↔ d = .inName) ∧
      (∀ d : ContraryDisagreement, d.showsMultiplicity = true) := by
  decide

/-- Subordination order of two genera under the same name (Τοπ. Α.15). -/
inductive GeneraSubordination where
  | notSubordinate
  | subordinate
  deriving DecidableEq, Fintype

/-- Genera of things under the same name in Τοπ. Α.15 order. -/
inductive SameNameGenera where
  | distinctNotSubordinate
  | subordinate
  deriving DecidableEq, Fintype

def SameNameGenera.subordination : SameNameGenera → GeneraSubordination
  | .distinctNotSubordinate => .notSubordinate
  | .subordinate => .subordinate

/-- The Τοπ. Α.15 division of genera under the same name. -/
-- ethica:begin sameNameGenera
def sameNameGenera : GeneraSubordination → SameNameGenera
  | .notSubordinate => .distinctNotSubordinate
  | .subordinate => .subordinate
-- ethica:end sameNameGenera

/-- Whether distinctness of accounts follows necessarily (Τοπ. Α.15). -/
-- ethica:begin sameNameGeneraNecessarilyDistinctAccount
def SameNameGenera.necessarilyDistinctAccount : SameNameGenera → Bool
  | .distinctNotSubordinate => true
  | .subordinate => false
-- ethica:end sameNameGeneraNecessarilyDistinctAccount

/-- Genera under the same name biject with `GeneraSubordination`, forcing distinct accounts iff
neither genus falls under the other (Τοπ. Α.15). -/
theorem same_name_genera_division :
    (∀ s, (sameNameGenera s).subordination = s) ∧
      (∀ g, sameNameGenera g.subordination = g) ∧
      Fintype.card SameNameGenera = 2 ∧
      (∀ g : SameNameGenera,
        g.necessarilyDistinctAccount = true ↔ g = .distinctNotSubordinate) := by
  decide

/-! ## Dialectical exchange: questioning and answering (Τοπ. Θ.1-8) -/

/-- Purpose for taking a premise beyond the necessary ones (Τοπ. Θ.1). -/
inductive ExtraPremisePurpose where
  | secureUniversal
  | argumentWeight
  | concealConclusion
  | argumentClarity
  deriving DecidableEq, Fintype

/-- The four kinds of non-necessary premises in Τοπ. Θ.1 order. -/
inductive ExtraPremiseKind where
  | forInduction
  | forWeight
  | forConcealment
  | forClarity
  deriving DecidableEq, Fintype

def ExtraPremiseKind.purpose : ExtraPremiseKind → ExtraPremisePurpose
  | .forInduction => .secureUniversal
  | .forWeight => .argumentWeight
  | .forConcealment => .concealConclusion
  | .forClarity => .argumentClarity

/-- The Τοπ. Θ.1 division of non-necessary dialectical premises. -/
-- ethica:begin extraPremiseKind
def extraPremiseKind : ExtraPremisePurpose → ExtraPremiseKind
  | .secureUniversal => .forInduction
  | .argumentWeight => .forWeight
  | .concealConclusion => .forConcealment
  | .argumentClarity => .forClarity
-- ethica:end extraPremiseKind

/-- Whether taken for the sake of contest (Τοπ. Θ.1). -/
-- ethica:begin extraPremiseForContest
def ExtraPremiseKind.forContest : ExtraPremiseKind → Bool
  | .forInduction => false
  | .forWeight => false
  | .forConcealment => true
  | .forClarity => false
-- ethica:end extraPremiseForContest

/-- Non-necessary premises biject with `ExtraPremisePurpose`, marking only concealment as for the
sake of contest (Τοπ. Θ.1). -/
theorem extra_premise_kind_division :
    (∀ p, (extraPremiseKind p).purpose = p) ∧
      (∀ k, extraPremiseKind k.purpose = k) ∧
      Fintype.card ExtraPremiseKind = 4 ∧
      (∀ k : ExtraPremiseKind, k.forContest = true ↔ k = .forConcealment) := by
  decide

/-- Mode of conducting a syllogism: ostensively vs via impossibility (Τοπ. Θ.2). -/
inductive CourseMode where
  | ostensive
  | toImpossibility
  deriving DecidableEq, Fintype

/-- Direct reasoning vs reductio ad impossibile in Τοπ. Θ.2 order. -/
inductive SyllogismCourse where
  | withoutImpossibility
  | throughImpossibility
  deriving DecidableEq, Fintype

def SyllogismCourse.mode : SyllogismCourse → CourseMode
  | .withoutImpossibility => .ostensive
  | .throughImpossibility => .toImpossibility

/-- The Τοπ. Θ.2 division of syllogism course. -/
-- ethica:begin syllogismCourse
def syllogismCourse : CourseMode → SyllogismCourse
  | .ostensive => .withoutImpossibility
  | .toImpossibility => .throughImpossibility
-- ethica:end syllogismCourse

/-- Whether to be used when conversing with another if both are available (Τοπ. Θ.2). -/
-- ethica:begin syllogismCourseUseWithOther
def SyllogismCourse.useWithOther : SyllogismCourse → Bool
  | .withoutImpossibility => true
  | .throughImpossibility => false
-- ethica:end syllogismCourseUseWithOther

/-- Direct and reductio courses biject with `CourseMode`, favouring direct reasoning in dialectical
conversation with another (Τοπ. Θ.2). -/
theorem syllogism_course_division :
    (∀ m, (syllogismCourse m).mode = m) ∧
      (∀ c, syllogismCourse c.mode = c) ∧
      Fintype.card SyllogismCourse = 2 ∧
      (∀ c : SyllogismCourse, c.useWithOther = true ↔ c = .withoutImpossibility) := by
  decide

/-- Source of difficulty in a hard-to-argue problem (Τοπ. Θ.3). -/
inductive HardProblemSource where
  | lackOfDefinition
  | multipleSenses
  | metaphor
  | proximityToPrinciples
  | unknownMode
  deriving DecidableEq, Fintype

/-- The five causes of hard-to-argue problems in Τοπ. Θ.3 order. -/
inductive HardProblemCause where
  | needsDefinition
  | saidInManyWays
  | saidByMetaphor
  | closeToPrinciples
  | unclearWhichMode
  deriving DecidableEq, Fintype

def HardProblemCause.source : HardProblemCause → HardProblemSource
  | .needsDefinition => .lackOfDefinition
  | .saidInManyWays => .multipleSenses
  | .saidByMetaphor => .metaphor
  | .closeToPrinciples => .proximityToPrinciples
  | .unclearWhichMode => .unknownMode

/-- The Τοπ. Θ.3 division of causes of hard-to-argue problems. -/
-- ethica:begin hardProblemCause
def hardProblemCause : HardProblemSource → HardProblemCause
  | .lackOfDefinition => .needsDefinition
  | .multipleSenses => .saidInManyWays
  | .metaphor => .saidByMetaphor
  | .proximityToPrinciples => .closeToPrinciples
  | .unknownMode => .unclearWhichMode
-- ethica:end hardProblemCause

/-- The five causes of hard-to-argue problems biject with `HardProblemSource` (Τοπ. Θ.3). -/
theorem hard_problem_cause_division :
    (∀ s, (hardProblemCause s).source = s) ∧
      (∀ c, hardProblemCause c.source = c) ∧
      Fintype.card HardProblemCause = 5 := by
  decide

/-- Role of a participant in dialectical exchange (Τοπ. Θ.4). -/
inductive DialogueRole where
  | questioner
  | answerer
  deriving DecidableEq, Fintype

/-- Proper task of questioner vs answerer in Τοπ. Θ.4 order. -/
inductive DialogueTask where
  | questionerTask
  | answererTask
  deriving DecidableEq, Fintype

def DialogueTask.role : DialogueTask → DialogueRole
  | .questionerTask => .questioner
  | .answererTask => .answerer

/-- The Τοπ. Θ.4 division of questioner and answerer tasks. -/
-- ethica:begin dialogueTask
def dialogueTask : DialogueRole → DialogueTask
  | .questioner => .questionerTask
  | .answerer => .answererTask
-- ethica:end dialogueTask

/-- Questioner and answerer tasks biject with `DialogueRole` (Τοπ. Θ.4). -/
theorem dialogue_task_division :
    (∀ r, (dialogueTask r).role = r) ∧
      (∀ t, dialogueTask t.role = t) ∧
      Fintype.card DialogueTask = 2 := by
  decide

/-- End pursued by a discourse meeting (Τοπ. Θ.5). -/
inductive MeetingGoal where
  | learnAndTeach
  | winContest
  | practiceAndTesting
  deriving DecidableEq, Fintype

/-- The three aims of discourse meetings in Τοπ. Θ.5 order. -/
inductive MeetingAim where
  | teachingAndLearning
  | contest
  | testingAndInquiry
  deriving DecidableEq, Fintype

def MeetingAim.goal : MeetingAim → MeetingGoal
  | .teachingAndLearning => .learnAndTeach
  | .contest => .winContest
  | .testingAndInquiry => .practiceAndTesting

/-- The Τοπ. Θ.5 division of discourse meeting aims. -/
-- ethica:begin meetingAim
def meetingAim : MeetingGoal → MeetingAim
  | .learnAndTeach => .teachingAndLearning
  | .winContest => .contest
  | .practiceAndTesting => .testingAndInquiry
-- ethica:end meetingAim

/-- Whether the meeting is competitive contest (Τοπ. Θ.5). -/
-- ethica:begin meetingAimIsCompetitive
def MeetingAim.isCompetitive : MeetingAim → Bool
  | .teachingAndLearning => false
  | .contest => true
  | .testingAndInquiry => false
-- ethica:end meetingAimIsCompetitive

/-- Discourse aims biject with `MeetingGoal`, isolating competitive contest (Τοπ. Θ.5). -/
theorem meeting_aim_division :
    (∀ g, (meetingAim g).goal = g) ∧
      (∀ a, meetingAim a.goal = a) ∧
      Fintype.card MeetingAim = 3 ∧
      (∀ a : MeetingAim, a.isCompetitive = true ↔ a = .contest) := by
  decide

/-- Opinion standing state of a thesis or premise (Τοπ. Θ.5). -/
inductive StandingState where
  | accepted
  | rejected
  | neutral
  deriving DecidableEq, Fintype

/-- Reputable, disreputable, or neutral thesis standing in Τοπ. Θ.5 order. -/
inductive ThesisStanding where
  | reputable
  | disreputable
  | neither
  deriving DecidableEq, Fintype

def ThesisStanding.state : ThesisStanding → StandingState
  | .reputable => .accepted
  | .disreputable => .rejected
  | .neither => .neutral

/-- The Τοπ. Θ.5 division of thesis standing. -/
-- ethica:begin thesisStanding
def thesisStanding : StandingState → ThesisStanding
  | .accepted => .reputable
  | .rejected => .disreputable
  | .neutral => .neither
-- ethica:end thesisStanding

/-- Standing of the opposed conclusion derived by the questioner (Τοπ. Θ.5). -/
-- ethica:begin thesisStandingConclusion
def ThesisStanding.conclusionStanding : ThesisStanding → ThesisStanding
  | .reputable => .disreputable
  | .disreputable => .reputable
  | .neither => .neither
-- ethica:end thesisStandingConclusion

/-- Thesis standing bijects with `StandingState`, and conclusion standing is an involution fixing
only `neither` (Τοπ. Θ.5). -/
theorem thesis_standing_division :
    (∀ s, (thesisStanding s).state = s) ∧
      (∀ t, thesisStanding t.state = t) ∧
      Fintype.card ThesisStanding = 3 ∧
      (∀ t : ThesisStanding, t.conclusionStanding.conclusionStanding = t) ∧
      (∀ t : ThesisStanding, t.conclusionStanding = t ↔ t = .neither) := by
  decide

/-- The six question assessments distinguished in Τοπ. Θ.6 (keeping the fourth branch scoped
specifically to `λίαν ἄδοξον`, not every disreputable relevant premise). -/
inductive QuestionAssessment where
  | acceptedNotRelevant
  | notAcceptedNotRelevant
  | acceptedRelevant
  | veryDisreputableRelevant
  | neitherNotRelevant
  | neitherRelevant
  deriving DecidableEq, Fintype

/-- The six answerer rules over `QuestionAssessment` in Τοπ. Θ.6 order. -/
inductive AnswerRule where
  | grantSayingAccepted
  | grantNotingNotAccepted
  | sayAcceptedButTooClose
  | sayFollowsButFoolish
  | grantWithoutQualification
  | noteDestroysOriginal
  deriving DecidableEq, Fintype

def AnswerRule.assessment : AnswerRule → QuestionAssessment
  | .grantSayingAccepted => .acceptedNotRelevant
  | .grantNotingNotAccepted => .notAcceptedNotRelevant
  | .sayAcceptedButTooClose => .acceptedRelevant
  | .sayFollowsButFoolish => .veryDisreputableRelevant
  | .grantWithoutQualification => .neitherNotRelevant
  | .noteDestroysOriginal => .neitherRelevant

/-- The Τοπ. Θ.6 division of the six answerer rules. -/
-- ethica:begin answerRule
def answerRule : QuestionAssessment → AnswerRule
  | .acceptedNotRelevant => .grantSayingAccepted
  | .notAcceptedNotRelevant => .grantNotingNotAccepted
  | .acceptedRelevant => .sayAcceptedButTooClose
  | .veryDisreputableRelevant => .sayFollowsButFoolish
  | .neitherNotRelevant => .grantWithoutQualification
  | .neitherRelevant => .noteDestroysOriginal
-- ethica:end answerRule

/-- The six answerer rules biject with `QuestionAssessment` (Τοπ. Θ.6). -/
theorem answer_rule_division :
    (∀ a, (answerRule a).assessment = a) ∧
      (∀ r, answerRule r.assessment = r) ∧
      Fintype.card AnswerRule = 6 := by
  decide

/-- Clarity and ambiguity status of a question (Τοπ. Θ.7). -/
inductive QuestionClarity where
  | unclear
  | ambiguousUniform
  | ambiguousMixed
  | clearAndSimple
  deriving DecidableEq, Fintype

/-- Answerer response to unclear, ambiguous, or simple questions in Τοπ. Θ.7 order. -/
inductive AmbiguityResponse where
  | sayNotUnderstood
  | grantOrDenySimply
  | pointOutMultiplicity
  | answerYesOrNo
  deriving DecidableEq, Fintype

def AmbiguityResponse.clarity : AmbiguityResponse → QuestionClarity
  | .sayNotUnderstood => .unclear
  | .grantOrDenySimply => .ambiguousUniform
  | .pointOutMultiplicity => .ambiguousMixed
  | .answerYesOrNo => .clearAndSimple

/-- The Τοπ. Θ.7 division of responses to unclear and ambiguous questions. -/
-- ethica:begin ambiguityResponse
def ambiguityResponse : QuestionClarity → AmbiguityResponse
  | .unclear => .sayNotUnderstood
  | .ambiguousUniform => .grantOrDenySimply
  | .ambiguousMixed => .pointOutMultiplicity
  | .clearAndSimple => .answerYesOrNo
-- ethica:end ambiguityResponse

/-- Whether a simple unqualified yes/no grant or denial is appropriate (Τοπ. Θ.7). -/
-- ethica:begin ambiguityResponseSimpleGrantOrDeny
def AmbiguityResponse.simpleGrantOrDeny : AmbiguityResponse → Bool
  | .sayNotUnderstood => false
  | .grantOrDenySimply => true
  | .pointOutMultiplicity => false
  | .answerYesOrNo => true
-- ethica:end ambiguityResponseSimpleGrantOrDeny

/-- Responses to question clarity biject with `QuestionClarity`, permitting simple yes/no answers
precisely for uniformly true/false ambiguities and clear simple questions (Τοπ. Θ.7). -/
theorem ambiguity_response_division :
    (∀ c, (ambiguityResponse c).clarity = c) ∧
      (∀ r, ambiguityResponse r.clarity = r) ∧
      Fintype.card AmbiguityResponse = 4 ∧
      (∀ r : AmbiguityResponse,
        r.simpleGrantOrDeny = true ↔ (r = .grantOrDenySimply ∨ r = .answerYesOrNo)) := by
  decide

/-- Function of a syllogistic premise in an argument (Τοπ. Θ.8). -/
inductive PremiseFunction where
  | necessaryPremise
  | forAnotherPremise
  deriving DecidableEq, Fintype

/-- Role of a syllogistic premise in Τοπ. Θ.8 order. -/
inductive SyllogisticPremiseRole where
  | fromWhichSyllogism
  | forSakeOfAnother
  deriving DecidableEq, Fintype

def SyllogisticPremiseRole.fn : SyllogisticPremiseRole → PremiseFunction
  | .fromWhichSyllogism => .necessaryPremise
  | .forSakeOfAnother => .forAnotherPremise

/-- The Τοπ. Θ.8 division of syllogistic premise roles. -/
-- ethica:begin syllogisticPremiseRole
def syllogisticPremiseRole : PremiseFunction → SyllogisticPremiseRole
  | .necessaryPremise => .fromWhichSyllogism
  | .forAnotherPremise => .forSakeOfAnother
-- ethica:end syllogisticPremiseRole

/-- Syllogistic premise roles biject with `PremiseFunction` (Τοπ. Θ.8). -/
theorem syllogistic_premise_role_division :
    (∀ f, (syllogisticPremiseRole f).fn = f) ∧
      (∀ r, syllogisticPremiseRole r.fn = r) ∧
      Fintype.card SyllogisticPremiseRole = 2 := by
  decide

/-! ## Topics VIII.9-14: Disreputable hypotheses, objections, argument kinds, falsity, begging, and skill -/

/-- Ways in which a hypothesis is disreputable (Τοπ. Θ.9). -/
inductive DisreputableWay where
  | absurdConsequences
  | contraryToWishes
  deriving DecidableEq, Fintype

/-- Species of disreputable hypothesis in Τοπ. Θ.9 order. -/
inductive DisreputableHypothesis where
  | yieldsAbsurdities
  | worseCharacter
  deriving DecidableEq, Fintype

def DisreputableHypothesis.way : DisreputableHypothesis → DisreputableWay
  | .yieldsAbsurdities => .absurdConsequences
  | .worseCharacter => .contraryToWishes

/-- The Τοπ. Θ.9 division of disreputable hypotheses. -/
-- ethica:begin disreputableHypothesis
def disreputableHypothesis : DisreputableWay → DisreputableHypothesis
  | .absurdConsequences => .yieldsAbsurdities
  | .contraryToWishes => .worseCharacter
-- ethica:end disreputableHypothesis

/-- Disreputable hypotheses biject with `DisreputableWay` (Τοπ. Θ.9). -/
theorem disreputable_hypothesis_division :
    (∀ w, (disreputableHypothesis w).way = w) ∧
      (∀ h, disreputableHypothesis h.way = h) ∧
      Fintype.card DisreputableHypothesis = 2 := by
  decide

/-- Ways of obstructing an argument from reaching its conclusion (Τοπ. Θ.10). -/
inductive ObstructionMode where
  | destroyCauseOfFalsity
  | questionerUnableToAdvance
  | badlyAskedPremises
  | moreTimeThanMeeting
  deriving DecidableEq, Fintype

/-- The four kinds of dialectical objection in Τοπ. Θ.10 order. -/
inductive ObjectionKind where
  | againstCauseOfFalsity
  | againstQuestioner
  | againstQuestionsAsked
  | againstTime
  deriving DecidableEq, Fintype

def ObjectionKind.mode : ObjectionKind → ObstructionMode
  | .againstCauseOfFalsity => .destroyCauseOfFalsity
  | .againstQuestioner => .questionerUnableToAdvance
  | .againstQuestionsAsked => .badlyAskedPremises
  | .againstTime => .moreTimeThanMeeting

/-- The Τοπ. Θ.10 division of the four kinds of objection. -/
-- ethica:begin objectionKind
def objectionKind : ObstructionMode → ObjectionKind
  | .destroyCauseOfFalsity => .againstCauseOfFalsity
  | .questionerUnableToAdvance => .againstQuestioner
  | .badlyAskedPremises => .againstQuestionsAsked
  | .moreTimeThanMeeting => .againstTime
-- ethica:end objectionKind

/-- Whether the objection is a genuine solution (Τοπ. Θ.10). -/
-- ethica:begin objectionKindIsSolution
def ObjectionKind.isSolution : ObjectionKind → Bool
  | .againstCauseOfFalsity => true
  | .againstQuestioner => false
  | .againstQuestionsAsked => false
  | .againstTime => false
-- ethica:end objectionKindIsSolution

/-- Whether the objection is the worst of the four (Τοπ. Θ.10). -/
-- ethica:begin objectionKindIsWorst
def ObjectionKind.isWorst : ObjectionKind → Bool
  | .againstCauseOfFalsity => false
  | .againstQuestioner => false
  | .againstQuestionsAsked => false
  | .againstTime => true
-- ethica:end objectionKindIsWorst

/-- The four kinds of objection biject with `ObstructionMode`; only destroying the cause of
falsity is a solution and only objecting against time is worst (Τοπ. Θ.10). -/
theorem objection_kind_division :
    (∀ m, (objectionKind m).mode = m) ∧
      (∀ o, objectionKind o.mode = o) ∧
      Fintype.card ObjectionKind = 4 ∧
      (∀ o : ObjectionKind, o.isSolution = true ↔ o = .againstCauseOfFalsity) ∧
      (∀ o : ObjectionKind, o.isWorst = true ↔ o = .againstTime) ∧
      (∀ o : ObjectionKind, ¬(o.isSolution = true ∧ o.isWorst = true)) := by
  decide

/-- Defining accounts of the four argument kinds (Τοπ. Θ.11). -/
inductive ArgumentDefinition where
  | demonstrativeSyllogism
  | dialecticalSyllogism
  | eristicSyllogism
  | dialecticalOfContradiction
  deriving DecidableEq, Fintype

/-- Philosopheme, epicheirema, sophism, and aporema in Τοπ. Θ.11 order. -/
inductive ArgumentKind where
  | philosopheme
  | epicheirema
  | sophism
  | aporema
  deriving DecidableEq, Fintype

def ArgumentKind.defn : ArgumentKind → ArgumentDefinition
  | .philosopheme => .demonstrativeSyllogism
  | .epicheirema => .dialecticalSyllogism
  | .sophism => .eristicSyllogism
  | .aporema => .dialecticalOfContradiction

/-- The Τοπ. Θ.11 division of the four argument kinds. -/
-- ethica:begin argumentKind
def argumentKind : ArgumentDefinition → ArgumentKind
  | .demonstrativeSyllogism => .philosopheme
  | .dialecticalSyllogism => .epicheirema
  | .eristicSyllogism => .sophism
  | .dialecticalOfContradiction => .aporema
-- ethica:end argumentKind

/-- Whether the argument kind is a dialectical syllogism (Τοπ. Θ.11). -/
-- ethica:begin argumentKindIsDialectical
def ArgumentKind.isDialectical : ArgumentKind → Bool
  | .philosopheme => false
  | .epicheirema => true
  | .sophism => false
  | .aporema => true
-- ethica:end argumentKindIsDialectical

/-- Whether the argument kind is a dialectical syllogism of contradiction (Τοπ. Θ.11). -/
-- ethica:begin argumentKindOfContradiction
def ArgumentKind.ofContradiction : ArgumentKind → Bool
  | .philosopheme => false
  | .epicheirema => false
  | .sophism => false
  | .aporema => true
-- ethica:end argumentKindOfContradiction

/-- The four argument kinds biject with `ArgumentDefinition`; both epicheirema and aporema are
dialectical, and aporema uniquely concerns contradiction (Τοπ. Θ.11). -/
theorem argument_kind_division :
    (∀ d, (argumentKind d).defn = d) ∧
      (∀ a, argumentKind a.defn = a) ∧
      Fintype.card ArgumentKind = 4 ∧
      (∀ a : ArgumentKind, a.isDialectical = true ↔ (a = .epicheirema ∨ a = .aporema)) ∧
      (∀ a : ArgumentKind, a.ofContradiction = true ↔ a = .aporema) ∧
      (∀ a : ArgumentKind, a.ofContradiction = true → a.isDialectical = true) := by
  decide

/-- Cause of an argument being called false (Τοπ. Θ.12). -/
inductive FalsityCause where
  | doesNotConclude
  | alienConclusion
  | alienMethod
  | falsePremises
  deriving DecidableEq, Fintype

/-- The four senses of a false argument in Τοπ. Θ.12 order. -/
inductive FalseArgumentMode where
  | seemsToConclude
  | notToProposed
  | notByProperMethod
  | throughFalsePremises
  deriving DecidableEq, Fintype

def FalseArgumentMode.cause : FalseArgumentMode → FalsityCause
  | .seemsToConclude => .doesNotConclude
  | .notToProposed => .alienConclusion
  | .notByProperMethod => .alienMethod
  | .throughFalsePremises => .falsePremises

/-- The Τοπ. Θ.12 division of the four senses of false argument. -/
-- ethica:begin falseArgumentMode
def falseArgumentMode : FalsityCause → FalseArgumentMode
  | .doesNotConclude => .seemsToConclude
  | .alienConclusion => .notToProposed
  | .alienMethod => .notByProperMethod
  | .falsePremises => .throughFalsePremises
-- ethica:end falseArgumentMode

/-- Whether the argument genuinely concludes (Τοπ. Θ.12). -/
-- ethica:begin falseArgumentModeConcludes
def FalseArgumentMode.concludes : FalseArgumentMode → Bool
  | .seemsToConclude => false
  | .notToProposed => true
  | .notByProperMethod => true
  | .throughFalsePremises => true
-- ethica:end falseArgumentModeConcludes

/-- Whether Τοπ. Θ.12 explicitly notes that the conclusion may still be true. -/
-- ethica:begin falseArgumentModeMayHaveTrueConclusion
def FalseArgumentMode.mayHaveTrueConclusion : FalseArgumentMode → Option Bool
  | .seemsToConclude => none
  | .notToProposed => none
  | .notByProperMethod => some true
  | .throughFalsePremises => some true
-- ethica:end falseArgumentModeMayHaveTrueConclusion

/-- The four senses of false argument biject with `FalsityCause`; all but the first genuinely
conclude, and the last two are explicitly noted to admit a true conclusion (Τοπ. Θ.12). -/
theorem false_argument_mode_division :
    (∀ c, (falseArgumentMode c).cause = c) ∧
      (∀ m, falseArgumentMode m.cause = m) ∧
      Fintype.card FalseArgumentMode = 4 ∧
      (∀ m : FalseArgumentMode, m.concludes = false ↔ m = .seemsToConclude) ∧
      (∀ m : FalseArgumentMode,
        m.mayHaveTrueConclusion = some true ↔
          (m = .notByProperMethod ∨ m = .throughFalsePremises)) ∧
      (∀ m : FalseArgumentMode, m.mayHaveTrueConclusion = some true → m.concludes = true) := by
  decide

/-- Ways of begging the original point (Τοπ. Θ.13). -/
inductive BeggingMode where
  | theVeryThingSought
  | universalWithOthers
  | particularSeparately
  | eachPartSeparately
  | necessaryConverse
  deriving DecidableEq, Fintype

/-- The five modes of begging the question in Τοπ. Θ.13 order. -/
inductive BeggingQuestionMode where
  | askWhatMustBeShown
  | universalForParticular
  | particularForUniversal
  | divideTheProposed
  | askNecessaryConverse
  deriving DecidableEq, Fintype

def BeggingQuestionMode.mode : BeggingQuestionMode → BeggingMode
  | .askWhatMustBeShown => .theVeryThingSought
  | .universalForParticular => .universalWithOthers
  | .particularForUniversal => .particularSeparately
  | .divideTheProposed => .eachPartSeparately
  | .askNecessaryConverse => .necessaryConverse

/-- The Τοπ. Θ.13 division of the five modes of begging the question. -/
-- ethica:begin beggingQuestionMode
def beggingQuestionMode : BeggingMode → BeggingQuestionMode
  | .theVeryThingSought => .askWhatMustBeShown
  | .universalWithOthers => .universalForParticular
  | .particularSeparately => .particularForUniversal
  | .eachPartSeparately => .divideTheProposed
  | .necessaryConverse => .askNecessaryConverse
-- ethica:end beggingQuestionMode

/-- Whether this mode is the most obvious way of begging the question (Τοπ. Θ.13). -/
-- ethica:begin beggingQuestionModeMostObvious
def BeggingQuestionMode.isMostObvious : BeggingQuestionMode → Bool
  | .askWhatMustBeShown => true
  | .universalForParticular => false
  | .particularForUniversal => false
  | .divideTheProposed => false
  | .askNecessaryConverse => false
-- ethica:end beggingQuestionModeMostObvious

/-- The five modes of begging the question biject with `BeggingMode`, with asking the very thing
to be proved uniquely most obvious (Τοπ. Θ.13). -/
theorem begging_question_mode_division :
    (∀ m, (beggingQuestionMode m).mode = m) ∧
      (∀ b, beggingQuestionMode b.mode = b) ∧
      Fintype.card BeggingQuestionMode = 5 ∧
      (∀ b : BeggingQuestionMode, b.isMostObvious = true ↔ b = .askWhatMustBeShown) := by
  decide

/-- Site of error separating begging the question from begging contraries (Τοπ. Θ.13). -/
inductive ErrorSite where
  | relativeToConclusion
  | amongPremises
  deriving DecidableEq, Fintype

/-- Begging the original point vs begging contraries in Τοπ. Θ.13 order. -/
inductive BeggingError where
  | beggingTheOriginal
  | beggingContraries
  deriving DecidableEq, Fintype

def BeggingError.site : BeggingError → ErrorSite
  | .beggingTheOriginal => .relativeToConclusion
  | .beggingContraries => .amongPremises

/-- The Τοπ. Θ.13 contrast between begging the question and begging contraries. -/
-- ethica:begin beggingError
def beggingError : ErrorSite → BeggingError
  | .relativeToConclusion => .beggingTheOriginal
  | .amongPremises => .beggingContraries
-- ethica:end beggingError

/-- Begging the original point and begging contraries biject with `ErrorSite` (Τοπ. Θ.13). -/
theorem begging_error_division :
    (∀ s, (beggingError s).site = s) ∧
      (∀ e, beggingError e.site = e) ∧
      Fintype.card BeggingError = 2 := by
  decide

/-- Multiplicity transformation characterizing the two tasks of dialectic (Τοπ. Θ.14). -/
inductive MultiplicityShift where
  | makeManyOne
  | makeOneMany
  deriving DecidableEq, Fintype

/-- Putting propositions vs raising objections in Τοπ. Θ.14 order. -/
inductive DialecticTask where
  | proposing
  | objecting
  deriving DecidableEq, Fintype

def DialecticTask.shift : DialecticTask → MultiplicityShift
  | .proposing => .makeManyOne
  | .objecting => .makeOneMany

/-- The Τοπ. Θ.14 division of the dialectician's two tasks. -/
-- ethica:begin dialecticTask
def dialecticTask : MultiplicityShift → DialecticTask
  | .makeManyOne => .proposing
  | .makeOneMany => .objecting
-- ethica:end dialecticTask

/-- The dialectician's two tasks biject with `MultiplicityShift` (Τοπ. Θ.14). -/
theorem dialectic_task_division :
    (∀ s, (dialecticTask s).shift = s) ∧
      (∀ t, dialecticTask t.shift = t) ∧
      Fintype.card DialecticTask = 2 := by
  decide

/-! ## Topics VII.1-5: Sameness, contrary definitions, comparisons, and refutation ways -/

/-- Whether two things called greatest or most choiceworthy are each numerically one (Τοπ. Η.1). -/
inductive GreatestUnity where
  | numericallyOne
  | notNumericallyOne
  deriving DecidableEq, Fintype

/-- Consequence for two things both called greatest/most choiceworthy in Τοπ. Η.1 order. -/
inductive GreatestConsequence where
  | identical
  | oneContainedInOther
  deriving DecidableEq, Fintype

def GreatestConsequence.unity : GreatestConsequence → GreatestUnity
  | .identical => .numericallyOne
  | .oneContainedInOther => .notNumericallyOne

/-- The Τοπ. Η.1 division of consequences of numerical unity for greatest things. -/
-- ethica:begin greatestConsequence
def greatestConsequence : GreatestUnity → GreatestConsequence
  | .numericallyOne => .identical
  | .notNumericallyOne => .oneContainedInOther
-- ethica:end greatestConsequence

/-- Consequences of calling two things greatest biject with `GreatestUnity` (Τοπ. Η.1). -/
theorem greatest_consequence_division :
    (∀ u, (greatestConsequence u).unity = u) ∧
      (∀ c, greatestConsequence c.unity = c) ∧
      Fintype.card GreatestConsequence = 2 := by
  decide

/-- Level of taxonomic divergence refuting numerical sameness (Τοπ. Η.1). -/
inductive DivergenceLevel where
  | notSameCategory
  | notSameGenus
  | sameGenusDifferentDifferentiae
  deriving DecidableEq, Fintype

/-- The three taxonomic divergences refuting sameness in Τοπ. Η.1 order. -/
inductive SamenessDivergence where
  | differentCategory
  | differentGenus
  | differentDifferentiae
  deriving DecidableEq, Fintype

def SamenessDivergence.level : SamenessDivergence → DivergenceLevel
  | .differentCategory => .notSameCategory
  | .differentGenus => .notSameGenus
  | .differentDifferentiae => .sameGenusDifferentDifferentiae

/-- The Τοπ. Η.1 division of taxonomic divergences against numerical sameness. -/
-- ethica:begin samenessDivergence
def samenessDivergence : DivergenceLevel → SamenessDivergence
  | .notSameCategory => .differentCategory
  | .notSameGenus => .differentGenus
  | .sameGenusDifferentDifferentiae => .differentDifferentiae
-- ethica:end samenessDivergence

/-- Taxonomic divergences against sameness biject with `DivergenceLevel` (Τοπ. Η.1). -/
theorem sameness_divergence_division :
    (∀ l, (samenessDivergence l).level = l) ∧
      (∀ d, samenessDivergence d.level = d) ∧
      Fintype.card SamenessDivergence = 3 := by
  decide

/-- Direction of a sameness topos (Τοπ. Η.2). -/
inductive ToposDirection where
  | destructive
  | constructive
  deriving DecidableEq, Fintype

/-- Destructive vs constructive sameness topoi in Τοπ. Η.2 order. -/
inductive SamenessTopos where
  | destructive
  | constructive
  deriving DecidableEq, Fintype

def SamenessTopos.direction : SamenessTopos → ToposDirection
  | .destructive => .destructive
  | .constructive => .constructive

/-- The Τοπ. Η.2 division of sameness topoi. -/
-- ethica:begin samenessTopos
def samenessTopos : ToposDirection → SamenessTopos
  | .destructive => .destructive
  | .constructive => .constructive
-- ethica:end samenessTopos

/-- Whether sameness topoi of this direction are useful for definition (Τοπ. Η.2). -/
-- ethica:begin samenessToposUsefulForDef
def SamenessTopos.usefulForDefinition : SamenessTopos → Bool
  | .destructive => true
  | .constructive => false
-- ethica:end samenessToposUsefulForDef

/-- Destructive and constructive sameness topoi biject with `ToposDirection`, with only
destructive topoi useful for definition (Τοπ. Η.2). -/
theorem sameness_topos_division :
    (∀ d, (samenessTopos d).direction = d) ∧
      (∀ t, samenessTopos t.direction = t) ∧
      Fintype.card SamenessTopos = 2 ∧
      (∀ t : SamenessTopos, t.usefulForDefinition = true ↔ t = .destructive) := by
  decide

/-- Genus/differentia contrariety relation for contrary definitions (Τοπ. Η.3). -/
inductive ContraryDefinitionRelation where
  | sameGenusContraryDifferentiae
  | contraryGeneraSameDifferentiae
  | bothGeneraAndDifferentiaeContrary
  deriving DecidableEq, Fintype

/-- The three admissible contrary-definition compositions in Τοπ. Η.3 order. -/
inductive ContraryDefinition where
  | sameGenusContraryDifferentiae
  | contraryGeneraSameDifferentiae
  | bothContrary
  deriving DecidableEq, Fintype

def ContraryDefinition.relation : ContraryDefinition → ContraryDefinitionRelation
  | .sameGenusContraryDifferentiae => .sameGenusContraryDifferentiae
  | .contraryGeneraSameDifferentiae => .contraryGeneraSameDifferentiae
  | .bothContrary => .bothGeneraAndDifferentiaeContrary

/-- The Τοπ. Η.3 division of contrary-definition compositions. -/
-- ethica:begin contraryDefinition
def contraryDefinition : ContraryDefinitionRelation → ContraryDefinition
  | .sameGenusContraryDifferentiae => .sameGenusContraryDifferentiae
  | .contraryGeneraSameDifferentiae => .contraryGeneraSameDifferentiae
  | .bothGeneraAndDifferentiaeContrary => .bothContrary
-- ethica:end contraryDefinition

/-- Constructing a contrary definition from genus and differentia contrariety: `(false, false)` is
impossible because contraries would share the same definition (Τοπ. Η.3). -/
-- ethica:begin contraryDefinitionFromRelations
def contraryDefinitionFromRelations : Bool × Bool → Option ContraryDefinition
  | (false, false) => none
  | (false, true) => some .sameGenusContraryDifferentiae
  | (true, false) => some .contraryGeneraSameDifferentiae
  | (true, true) => some .bothContrary
-- ethica:end contraryDefinitionFromRelations

/-- The three contrary-definition compositions biject with `ContraryDefinitionRelation`, and
`contraryDefinitionFromRelations` returns `none` iff neither genera nor differentiae are contrary
(Τοπ. Η.3). -/
theorem contrary_definition_division :
    (∀ r, (contraryDefinition r).relation = r) ∧
      (∀ c, contraryDefinition c.relation = c) ∧
      Fintype.card ContraryDefinition = 3 ∧
      (∀ g d : Bool, contraryDefinitionFromRelations (g, d) = none ↔ (g = false ∧ d = false)) ∧
      (∀ c : ContraryDefinition, ∃ g d : Bool, contraryDefinitionFromRelations (g, d) = some c) := by
  decide

/-- Cardinality of definitions vs subjects compared from the more/similar (Τοπ. Η.3). -/
inductive ComparisonTerms where
  | twoDefsTwoSubjects
  | oneDefTwoSubjects
  | twoDefsOneSubject
  deriving DecidableEq, Fintype

/-- The three definition-comparison shapes in Τοπ. Η.3 order. -/
inductive DefinitionComparison where
  | twoToTwo
  | oneToTwo
  | twoToOne
  deriving DecidableEq, Fintype

def DefinitionComparison.terms : DefinitionComparison → ComparisonTerms
  | .twoToTwo => .twoDefsTwoSubjects
  | .oneToTwo => .oneDefTwoSubjects
  | .twoToOne => .twoDefsOneSubject

/-- The Τοπ. Η.3 division of definition comparisons from the more and similar. -/
-- ethica:begin definitionComparison
def definitionComparison : ComparisonTerms → DefinitionComparison
  | .twoDefsTwoSubjects => .twoToTwo
  | .oneDefTwoSubjects => .oneToTwo
  | .twoDefsOneSubject => .twoToOne
-- ethica:end definitionComparison

/-- Whether the comparison is useful for establishing a definition (Τοπ. Η.3). -/
-- ethica:begin definitionComparisonUseful
def DefinitionComparison.usefulForEstablishing : DefinitionComparison → Bool
  | .twoToTwo => true
  | .oneToTwo => false
  | .twoToOne => false
-- ethica:end definitionComparisonUseful

/-- Definition comparisons biject with `ComparisonTerms`, with only `twoToTwo` useful for
establishing a definition (Τοπ. Η.3). -/
theorem definition_comparison_division :
    (∀ t, (definitionComparison t).terms = t) ∧
      (∀ c, definitionComparison c.terms = c) ∧
      Fintype.card DefinitionComparison = 3 ∧
      (∀ c : DefinitionComparison, c.usefulForEstablishing = true ↔ c = .twoToTwo) := by
  decide

/-- Strength characterizing each class of ready-at-hand definition topoi (Τοπ. Η.4). -/
inductive ToposStrength where
  | mostUsefulForMost
  | mostEffectiveOfRest
  deriving DecidableEq, Fintype

/-- The two classes of definition topoi to keep ready at hand in Τοπ. Η.4 order. -/
inductive ReadyToposKind where
  | mostOpportune
  | mostCommon
  deriving DecidableEq, Fintype

def ReadyToposKind.strength : ReadyToposKind → ToposStrength
  | .mostOpportune => .mostUsefulForMost
  | .mostCommon => .mostEffectiveOfRest

/-- The Τοπ. Η.4 division of ready-at-hand definition topoi. -/
-- ethica:begin readyToposKind
def readyToposKind : ToposStrength → ReadyToposKind
  | .mostUsefulForMost => .mostOpportune
  | .mostEffectiveOfRest => .mostCommon
-- ethica:end readyToposKind

/-- Ready-at-hand definition topos classes biject with `ToposStrength` (Τοπ. Η.4). -/
theorem ready_topos_kind_division :
    (∀ s, (readyToposKind s).strength = s) ∧
      (∀ k, readyToposKind k.strength = k) ∧
      Fintype.card ReadyToposKind = 2 := by
  decide

/-- Universal vs particular accident problem in Τοπ. Η.5 order. -/
inductive AccidentProblem where
  | universal
  | particular
  deriving DecidableEq, Fintype

def AccidentProblem.quantity : AccidentProblem → Quantity
  | .universal => .universal
  | .particular => .particular

/-- The Τοπ. Η.5 division of accident problems over `Quantity`. -/
-- ethica:begin accidentProblem
def accidentProblem : Quantity → AccidentProblem
  | .universal => .universal
  | .particular => .particular
-- ethica:end accidentProblem

/-- Whether an accident problem is easier to refute than to establish (Τοπ. Η.5). -/
-- ethica:begin accidentProblemEasierToRefute
def AccidentProblem.easierToRefute : AccidentProblem → Bool
  | .universal => true
  | .particular => false
-- ethica:end accidentProblemEasierToRefute

/-- Whether an accident problem is easier to establish than to refute (Τοπ. Η.5). -/
-- ethica:begin accidentProblemEasierToEstablish
def AccidentProblem.easierToEstablish : AccidentProblem → Bool
  | .universal => false
  | .particular => true
-- ethica:end accidentProblemEasierToEstablish

/-- Accident problems biject with `Quantity`, with refutation and establishment ease exact
complements (Τοπ. Η.5). -/
theorem accident_problem_division :
    (∀ q, (accidentProblem q).quantity = q) ∧
      (∀ p, accidentProblem p.quantity = p) ∧
      Fintype.card AccidentProblem = 2 ∧
      (∀ p : AccidentProblem, p.easierToRefute = true ↔ p = .universal) ∧
      (∀ p : AccidentProblem, p.easierToEstablish = !p.easierToRefute) := by
  decide

/-- Whether a predicable co-signifies how it belongs (Τοπ. Η.5). -/
inductive ModeCoSignification where
  | coSignifiesHow
  | doesNotCoSignifyHow
  deriving DecidableEq, Fintype

/-- Number of ways to refute a predicable in Τοπ. Η.5 order. -/
inductive RefutationWays where
  | twoWays
  | oneWay
  deriving DecidableEq, Fintype

def RefutationWays.coSignification : RefutationWays → ModeCoSignification
  | .twoWays => .coSignifiesHow
  | .oneWay => .doesNotCoSignifyHow

/-- The Τοπ. Η.5 division of predicable refutation ways. -/
-- ethica:begin refutationWays
def refutationWays : ModeCoSignification → RefutationWays
  | .coSignifiesHow => .twoWays
  | .doesNotCoSignifyHow => .oneWay
-- ethica:end refutationWays

/-- Refutation ways of each `Predicable` (Τοπ. Η.5). -/
-- ethica:begin refutationWaysOfPredicable
def refutationWaysOfPredicable : Predicable → RefutationWays
  | .definition => .twoWays
  | .property => .twoWays
  | .genus => .twoWays
  | .accident => .oneWay
-- ethica:end refutationWaysOfPredicable

/-- Refutation ways biject with `ModeCoSignification`, and accident is uniquely refuted in one way
only among the four predicables (Τοπ. Η.5). -/
theorem refutation_ways_division :
    (∀ c, (refutationWays c).coSignification = c) ∧
      (∀ w, refutationWays w.coSignification = w) ∧
      Fintype.card RefutationWays = 2 ∧
      (∀ p : Predicable, refutationWaysOfPredicable p = .oneWay ↔ p = .accident) := by
  decide

/-! ## Topics III.1-6: Comparative choiceworthiness and particular-problem refutation -/

/-- Science measure comparing unqualifiedly better against better-for-someone (Τοπ. Γ.1). -/
inductive ScienceMeasure where
  | byBetterScience
  | byProperScience
  deriving DecidableEq, Fintype

/-- Unqualifiedly vs relatively more choiceworthy by science in Τοπ. Γ.1 order. -/
inductive ScienceChoiceworthy where
  | unqualifiedlyMoreChoiceworthy
  | forSomeoneMoreChoiceworthy
  deriving DecidableEq, Fintype

def ScienceChoiceworthy.measure : ScienceChoiceworthy → ScienceMeasure
  | .unqualifiedlyMoreChoiceworthy => .byBetterScience
  | .forSomeoneMoreChoiceworthy => .byProperScience

/-- The Τοπ. Γ.1 division of unqualified vs relative choiceworthiness by science. -/
-- ethica:begin scienceChoiceworthy
def scienceChoiceworthy : ScienceMeasure → ScienceChoiceworthy
  | .byBetterScience => .unqualifiedlyMoreChoiceworthy
  | .byProperScience => .forSomeoneMoreChoiceworthy
-- ethica:end scienceChoiceworthy

/-- Unqualified and relative science choiceworthiness biject with `ScienceMeasure` (Τοπ. Γ.1). -/
theorem science_choiceworthy_division :
    (∀ m, (scienceChoiceworthy m).measure = m) ∧
      (∀ c, scienceChoiceworthy c.measure = c) ∧
      Fintype.card ScienceChoiceworthy = 2 := by
  decide

/-- Causal mode: per se vs incidental (Τοπ. Γ.1). -/
inductive CauseMode where
  | perSe
  | incidental
  deriving DecidableEq, Fintype

/-- Per-se vs incidental cause of good or evil in Τοπ. Γ.1 order. -/
inductive GoodCause where
  | perSeCause
  | incidentalCause
  deriving DecidableEq, Fintype

def GoodCause.mode : GoodCause → CauseMode
  | .perSeCause => .perSe
  | .incidentalCause => .incidental

/-- The Τοπ. Γ.1 division of per-se vs incidental causes of good or evil. -/
-- ethica:begin goodCause
def goodCause : CauseMode → GoodCause
  | .perSe => .perSeCause
  | .incidental => .incidentalCause
-- ethica:end goodCause

/-- Whether the cause is more choiceworthy when causing good (Τοπ. Γ.1). -/
-- ethica:begin goodCauseMoreChoiceworthyForGood
def GoodCause.moreChoiceworthyForGood : GoodCause → Bool
  | .perSeCause => true
  | .incidentalCause => false
-- ethica:end goodCauseMoreChoiceworthyForGood

/-- Whether the cause is more avoidable when causing evil (Τοπ. Γ.1). -/
-- ethica:begin goodCauseMoreAvoidableForEvil
def GoodCause.moreAvoidableForEvil : GoodCause → Bool
  | .perSeCause => true
  | .incidentalCause => false
-- ethica:end goodCauseMoreAvoidableForEvil

/-- Per-se and incidental causes biject with `CauseMode`, and the per-se cause is both more
choiceworthy for good and more avoidable for evil (Τοπ. Γ.1). -/
theorem good_cause_division :
    (∀ m, (goodCause m).mode = m) ∧
      (∀ c, goodCause c.mode = c) ∧
      Fintype.card GoodCause = 2 ∧
      (∀ c : GoodCause, c.moreChoiceworthyForGood = true ↔ c = .perSeCause) ∧
      (∀ c : GoodCause, c.moreAvoidableForEvil = c.moreChoiceworthyForGood) := by
  decide

/-- Temporal position of a consequence: prior vs posterior (Τοπ. Γ.2). -/
inductive ConsequenceTime where
  | prior
  | posterior
  deriving DecidableEq, Fintype

/-- Inquiry from prior vs posterior consequences in Τοπ. Γ.2 order. -/
inductive ConsequenceInquiry where
  | priorConsequence
  | posteriorConsequence
  deriving DecidableEq, Fintype

def ConsequenceInquiry.time : ConsequenceInquiry → ConsequenceTime
  | .priorConsequence => .prior
  | .posteriorConsequence => .posterior

/-- The Τοπ. Γ.2 division of prior vs posterior consequence inquiry. -/
-- ethica:begin consequenceInquiry
def consequenceInquiry : ConsequenceTime → ConsequenceInquiry
  | .prior => .priorConsequence
  | .posterior => .posteriorConsequence
-- ethica:end consequenceInquiry

/-- Whether this consequence is for the most part better (Τοπ. Γ.2). -/
-- ethica:begin consequenceInquiryUsuallyBetter
def ConsequenceInquiry.usuallyBetter : ConsequenceInquiry → Bool
  | .priorConsequence => false
  | .posteriorConsequence => true
-- ethica:end consequenceInquiryUsuallyBetter

/-- Prior and posterior consequence inquiries biject with `ConsequenceTime`, with the posterior
consequence uniquely usually better (Τοπ. Γ.2). -/
theorem consequence_inquiry_division :
    (∀ t, (consequenceInquiry t).time = t) ∧
      (∀ i, consequenceInquiry i.time = i) ∧
      Fintype.card ConsequenceInquiry = 2 ∧
      (∀ i : ConsequenceInquiry, i.usuallyBetter = true ↔ i = .posteriorConsequence) := by
  decide

/-- Rank in life separating noble superfluities from bare necessities (Τοπ. Γ.2). -/
inductive LifeRank where
  | nobleAddedToNecessities
  | bareLivingNecessary
  deriving DecidableEq, Fintype

/-- Superfluity vs necessity in Τοπ. Γ.2 order. -/
inductive SuperfluityOrNecessity where
  | fromSuperfluity
  | necessary
  deriving DecidableEq, Fintype

def SuperfluityOrNecessity.rank : SuperfluityOrNecessity → LifeRank
  | .fromSuperfluity => .nobleAddedToNecessities
  | .necessary => .bareLivingNecessary

/-- The Τοπ. Γ.2 division of superfluity vs necessity. -/
-- ethica:begin superfluityOrNecessity
def superfluityOrNecessity : LifeRank → SuperfluityOrNecessity
  | .nobleAddedToNecessities => .fromSuperfluity
  | .bareLivingNecessary => .necessary
-- ethica:end superfluityOrNecessity

/-- Whether this class is unconditionally better (though not always more choiceworthy, Τοπ. Γ.2). -/
-- ethica:begin superfluityOrNecessityBetter
def SuperfluityOrNecessity.isBetter : SuperfluityOrNecessity → Bool
  | .fromSuperfluity => true
  | .necessary => false
-- ethica:end superfluityOrNecessityBetter

/-- Superfluity and necessity biject with `LifeRank`, with superfluity uniquely better (Τοπ. Γ.2). -/
theorem superfluity_or_necessity_division :
    (∀ r, (superfluityOrNecessity r).rank = r) ∧
      (∀ s, superfluityOrNecessity s.rank = s) ∧
      Fintype.card SuperfluityOrNecessity = 2 ∧
      (∀ s : SuperfluityOrNecessity, s.isBetter = true ↔ s = .fromSuperfluity) := by
  decide

/-- Unobserved-action criterion separating intrinsic choice from reputation (Τοπ. Γ.3). -/
inductive WitnessCriterion where
  | pursuedEvenUnseen
  | notPursuedIfUnseen
  deriving DecidableEq, Fintype

/-- Intrinsic choiceworthiness vs choice for reputation in Τοπ. Γ.3 order. -/
inductive ChoiceSource where
  | forItself
  | forReputation
  deriving DecidableEq, Fintype

def ChoiceSource.criterion : ChoiceSource → WitnessCriterion
  | .forItself => .pursuedEvenUnseen
  | .forReputation => .notPursuedIfUnseen

/-- The Τοπ. Γ.3 division of intrinsic vs reputation choiceworthiness. -/
-- ethica:begin choiceSource
def choiceSource : WitnessCriterion → ChoiceSource
  | .pursuedEvenUnseen => .forItself
  | .notPursuedIfUnseen => .forReputation
-- ethica:end choiceSource

/-- Whether this source is more choiceworthy (Τοπ. Γ.3). -/
-- ethica:begin choiceSourceMoreChoiceworthy
def ChoiceSource.moreChoiceworthy : ChoiceSource → Bool
  | .forItself => true
  | .forReputation => false
-- ethica:end choiceSourceMoreChoiceworthy

/-- Intrinsic and reputation choiceworthiness biject with `WitnessCriterion`, with intrinsic choice
uniquely more choiceworthy (Τοπ. Γ.3). -/
theorem choice_source_division :
    (∀ c, (choiceSource c).criterion = c) ∧
      (∀ s, choiceSource s.criterion = s) ∧
      Fintype.card ChoiceSource = 2 ∧
      (∀ s : ChoiceSource, s.moreChoiceworthy = true ↔ s = .forItself) := by
  decide

/-- Use of relative excess in choiceworthiness topoi (Τοπ. Γ.4). -/
inductive ExcessUse where
  | withRelativeExcess
  | excessRemoved
  deriving DecidableEq, Fintype

/-- Comparative vs unqualified choiceworthy/avoidable demonstration in Τοπ. Γ.4 order. -/
inductive ChoiceworthyProof where
  | mutualComparison
  | unqualifiedChoiceworthyOrAvoidable
  deriving DecidableEq, Fintype

def ChoiceworthyProof.use : ChoiceworthyProof → ExcessUse
  | .mutualComparison => .withRelativeExcess
  | .unqualifiedChoiceworthyOrAvoidable => .excessRemoved

/-- The Τοπ. Γ.4 division of comparative vs unqualified choiceworthiness proofs. -/
-- ethica:begin choiceworthyProof
def choiceworthyProof : ExcessUse → ChoiceworthyProof
  | .withRelativeExcess => .mutualComparison
  | .excessRemoved => .unqualifiedChoiceworthyOrAvoidable
-- ethica:end choiceworthyProof

/-- Comparative and unqualified choiceworthiness proofs biject with `ExcessUse` (Τοπ. Γ.4). -/
theorem choiceworthy_proof_division :
    (∀ u, (choiceworthyProof u).use = u) ∧
      (∀ p, choiceworthyProof p.use = p) ∧
      Fintype.card ChoiceworthyProof = 2 := by
  decide

/-- Sign of change under addition or subtraction (Τοπ. Γ.5). -/
inductive ChangeSign where
  | makesWholeMore
  | makesRemainderLess
  deriving DecidableEq, Fintype

/-- Addition vs subtraction degree criterion in Τοπ. Γ.5 order. -/
inductive DegreeCriterion where
  | fromAddition
  | fromSubtraction
  deriving DecidableEq, Fintype

def DegreeCriterion.sign : DegreeCriterion → ChangeSign
  | .fromAddition => .makesWholeMore
  | .fromSubtraction => .makesRemainderLess

/-- The Τοπ. Γ.5 division of addition vs subtraction degree criteria. -/
-- ethica:begin degreeCriterion
def degreeCriterion : ChangeSign → DegreeCriterion
  | .makesWholeMore => .fromAddition
  | .makesRemainderLess => .fromSubtraction
-- ethica:end degreeCriterion

/-- Addition and subtraction degree criteria biject with `ChangeSign` (Τοπ. Γ.5). -/
theorem degree_criterion_division :
    (∀ s, (degreeCriterion s).sign = s) ∧
      (∀ c, degreeCriterion c.sign = c) ∧
      Fintype.card DegreeCriterion = 2 := by
  decide

/-- Comparison mode for particular problems: more, similar, less (Τοπ. Γ.6). -/
inductive ComparisonMode where
  | more
  | similar
  | less
  deriving DecidableEq, Fintype

/-- Particular-problem comparison topoi in Τοπ. Γ.6 exposition order. -/
inductive ParticularComparison where
  | fromMore
  | fromSimilar
  | fromLess
  deriving DecidableEq, Fintype

def ParticularComparison.mode : ParticularComparison → ComparisonMode
  | .fromMore => .more
  | .fromSimilar => .similar
  | .fromLess => .less

/-- The Τοπ. Γ.6 division of particular-problem comparison topoi. -/
-- ethica:begin particularComparison
def particularComparison : ComparisonMode → ParticularComparison
  | .more => .fromMore
  | .similar => .fromSimilar
  | .less => .fromLess
-- ethica:end particularComparison

/-- Whether Τοπ. Γ.6 explicitly states the comparison can refute a particular problem. -/
-- ethica:begin particularComparisonRefutes
def ParticularComparison.canRefute : ParticularComparison → Option Bool
  | .fromMore => some true
  | .fromSimilar => some true
  | .fromLess => some false
-- ethica:end particularComparisonRefutes

/-- Whether Τοπ. Γ.6 explicitly states the comparison can establish a particular problem. -/
-- ethica:begin particularComparisonEstablishes
def ParticularComparison.canEstablish : ParticularComparison → Option Bool
  | .fromMore => none
  | .fromSimilar => some true
  | .fromLess => some true
-- ethica:end particularComparisonEstablishes

/-- Particular-problem comparison topoi biject with `ComparisonMode`: `fromMore` and `fromSimilar`
explicitly refute while `fromLess` cannot, and `fromSimilar` and `fromLess` explicitly establish
while `fromMore` is left open (Τοπ. Γ.6). -/
theorem particular_comparison_division :
    (∀ m, (particularComparison m).mode = m) ∧
      (∀ c, particularComparison c.mode = c) ∧
      Fintype.card ParticularComparison = 3 ∧
      (∀ c : ParticularComparison, c.canRefute = some true ↔ (c = .fromMore ∨ c = .fromSimilar)) ∧
      (∀ c : ParticularComparison, c.canRefute = some false ↔ c = .fromLess) ∧
      (∀ c : ParticularComparison, c.canEstablish = some true ↔ (c = .fromSimilar ∨ c = .fromLess)) ∧
      (∀ c : ParticularComparison, c.canEstablish = none ↔ c = .fromMore) := by
  decide

/-- Degree of specification of a particular thesis (Τοπ. Γ.6). -/
inductive SpecificationLevel where
  | holdsOrNotOfSome
  | holdsOfSomeNotOfSome
  | oneAloneUnnamed
  | oneAloneNamed
  deriving DecidableEq, Fintype

/-- The four levels of particular-thesis determination in Τοπ. Γ.6 order. -/
inductive ParticularThesis where
  | indefinite
  | definite
  | oneAlone
  | furtherSpecified
  deriving DecidableEq, Fintype

def ParticularThesis.level : ParticularThesis → SpecificationLevel
  | .indefinite => .holdsOrNotOfSome
  | .definite => .holdsOfSomeNotOfSome
  | .oneAlone => .oneAloneUnnamed
  | .furtherSpecified => .oneAloneNamed

/-- The Τοπ. Γ.6 division of particular-thesis determination levels. -/
-- ethica:begin particularThesis
def particularThesis : SpecificationLevel → ParticularThesis
  | .holdsOrNotOfSome => .indefinite
  | .holdsOfSomeNotOfSome => .definite
  | .oneAloneUnnamed => .oneAlone
  | .oneAloneNamed => .furtherSpecified
-- ethica:end particularThesis

/-- Number of ways to refute each particular thesis: 1, 2, 3, or 4 (Τοπ. Γ.6). -/
-- ethica:begin particularThesisRefutationCount
def ParticularThesis.refutationCount : ParticularThesis → Nat
  | .indefinite => 1
  | .definite => 2
  | .oneAlone => 3
  | .furtherSpecified => 4
-- ethica:end particularThesisRefutationCount

/-- Particular theses biject with `SpecificationLevel`, and `refutationCount` injects the four
levels onto `{1, 2, 3, 4}` (Τοπ. Γ.6). -/
theorem particular_thesis_division :
    (∀ l, (particularThesis l).level = l) ∧
      (∀ t, particularThesis t.level = t) ∧
      Fintype.card ParticularThesis = 4 ∧
      (∀ a b : ParticularThesis, a.refutationCount = b.refutationCount → a = b) ∧
      (∀ t : ParticularThesis, 1 ≤ t.refutationCount ∧ t.refutationCount ≤ 4) := by
  decide

/-! ## Genus divisions (Τοπ. Δ.1-6) -/

/-- Relative extension between putative genus and species (Τοπ. Δ.1). -/
inductive ExtensionRelation where
  | speciesWider
  | genusWider
  | equal
  deriving DecidableEq, Fintype

/-- Extension cases of putative genus vs species in Τοπ. Δ.1 exposition order. -/
inductive GenusExtension where
  | speciesWider
  | genusWider
  | equal
  deriving DecidableEq, Fintype

def GenusExtension.relation : GenusExtension → ExtensionRelation
  | .speciesWider => .speciesWider
  | .genusWider => .genusWider
  | .equal => .equal

/-- The Τοπ. Δ.1 division of genus-species extension. -/
-- ethica:begin genusExtension
def genusExtension : ExtensionRelation → GenusExtension
  | .speciesWider => .speciesWider
  | .genusWider => .genusWider
  | .equal => .equal
-- ethica:end genusExtension

/-- Whether the extension allows a genuine genus: only when the genus is wider (Τοπ. Δ.1). -/
-- ethica:begin genusExtensionAdmitsGenus
def GenusExtension.admitsGenus : GenusExtension → Bool
  | .speciesWider => false
  | .genusWider => true
  | .equal => false
-- ethica:end genusExtensionAdmitsGenus

/-- Genus-species extension bijects with `ExtensionRelation`, and only `genusWider` admits a
genus (Τοπ. Δ.1). -/
theorem genus_extension_division :
    (∀ r, (genusExtension r).relation = r) ∧
      (∀ e, genusExtension e.relation = e) ∧
      Fintype.card GenusExtension = 3 ∧
      (∀ e : GenusExtension, e.admitsGenus = true ↔ e = .genusWider) := by
  decide

/-- Scope of participation in a genus (Τοπ. Δ.1). -/
inductive ParticipationScope where
  | genusOnly
  | genusAndSpecies
  deriving DecidableEq, Fintype

/-- Participants in a genus in Τοπ. Δ.1 exposition order. -/
inductive GenusParticipant where
  | firstDivisionSpecies
  | alsoSpeciesParticipant
  deriving DecidableEq, Fintype

def GenusParticipant.scope : GenusParticipant → ParticipationScope
  | .firstDivisionSpecies => .genusOnly
  | .alsoSpeciesParticipant => .genusAndSpecies

/-- The Τοπ. Δ.1 division of genus participants. -/
-- ethica:begin genusParticipant
def genusParticipant : ParticipationScope → GenusParticipant
  | .genusOnly => .firstDivisionSpecies
  | .genusAndSpecies => .alsoSpeciesParticipant
-- ethica:end genusParticipant

/-- Whether a participant in a genus must also partake of one of its species (Τοπ. Δ.1). -/
-- ethica:begin genusParticipantOfSpecies
def GenusParticipant.partakesOfSpecies : GenusParticipant → Bool
  | .firstDivisionSpecies => false
  | .alsoSpeciesParticipant => true
-- ethica:end genusParticipantOfSpecies

/-- Genus participants biject with `ParticipationScope`, and every participant other than a
first-division species partakes of a species as well (Τοπ. Δ.1). -/
theorem genus_participant_division :
    (∀ s, (genusParticipant s).scope = s) ∧
      (∀ p, genusParticipant p.scope = p) ∧
      Fintype.card GenusParticipant = 2 ∧
      (∀ p : GenusParticipant, p.partakesOfSpecies = true ↔ p = .alsoSpeciesParticipant) := by
  decide

/-- Community criterion between two genera posited of the same species (Τοπ. Δ.2). -/
inductive GeneraCommunityCriterion where
  | oneUnderOther
  | underCommonGenus
  | noCommunity
  deriving DecidableEq, Fintype

/-- Relation between two genera posited of one species in Τοπ. Δ.2 order. -/
inductive TwoGeneraRelation where
  | subordinate
  | underSameGenus
  | neither
  deriving DecidableEq, Fintype

def TwoGeneraRelation.criterion : TwoGeneraRelation → GeneraCommunityCriterion
  | .subordinate => .oneUnderOther
  | .underSameGenus => .underCommonGenus
  | .neither => .noCommunity

/-- The Τοπ. Δ.2 division of two-genera relations. -/
-- ethica:begin twoGeneraRelation
def twoGeneraRelation : GeneraCommunityCriterion → TwoGeneraRelation
  | .oneUnderOther => .subordinate
  | .underCommonGenus => .underSameGenus
  | .noCommunity => .neither
-- ethica:end twoGeneraRelation

/-- Whether one of the two genera contains the other (Τοπ. Δ.2). -/
-- ethica:begin twoGeneraContainsOther
def TwoGeneraRelation.containsOther : TwoGeneraRelation → Bool
  | .subordinate => true
  | .underSameGenus => false
  | .neither => false
-- ethica:end twoGeneraContainsOther

/-- Whether the relation satisfies the necessary condition for two genera of the same species
(Τοπ. Δ.2). -/
-- ethica:begin twoGeneraAdmitsCommon
def TwoGeneraRelation.admitsCommonGenera : TwoGeneraRelation → Bool
  | .subordinate => true
  | .underSameGenus => true
  | .neither => false
-- ethica:end twoGeneraAdmitsCommon

/-- Two-genera relations biject with `GeneraCommunityCriterion`: containment implies admissibility,
and `neither` refutes the posited genus (Τοπ. Δ.2). -/
theorem two_genera_relation_division :
    (∀ c, (twoGeneraRelation c).criterion = c) ∧
      (∀ r, twoGeneraRelation r.criterion = r) ∧
      Fintype.card TwoGeneraRelation = 3 ∧
      (∀ r : TwoGeneraRelation, r.containsOther = true ↔ r = .subordinate) ∧
      (∀ r : TwoGeneraRelation,
        r.admitsCommonGenera = true ↔ (r = .subordinate ∨ r = .underSameGenus)) ∧
      (∀ r : TwoGeneraRelation, r.containsOther = true → r.admitsCommonGenera = true) := by
  decide

/-- What is disputed when establishing a genus via higher genera (Τοπ. Δ.2). -/
inductive DisputeKind where
  | asGenusOnly
  | belongsUnqualifiedly
  deriving DecidableEq, Fintype

/-- Establishment conditions for a genus via a higher genus in Τοπ. Δ.2 order. -/
inductive GenusEstablishmentCondition where
  | disputedAsGenus
  | disputedUnqualifiedly
  deriving DecidableEq, Fintype

def GenusEstablishmentCondition.dispute : GenusEstablishmentCondition → DisputeKind
  | .disputedAsGenus => .asGenusOnly
  | .disputedUnqualifiedly => .belongsUnqualifiedly

/-- The Τοπ. Δ.2 division of genus-establishment conditions. -/
-- ethica:begin genusEstablishmentCondition
def genusEstablishmentCondition : DisputeKind → GenusEstablishmentCondition
  | .asGenusOnly => .disputedAsGenus
  | .belongsUnqualifiedly => .disputedUnqualifiedly
-- ethica:end genusEstablishmentCondition

/-- Whether showing a higher genus in the what-it-is suffices (Τοπ. Δ.2). -/
-- ethica:begin genusEstablishmentHigherSuffices
def GenusEstablishmentCondition.higherGenusSuffices : GenusEstablishmentCondition → Bool
  | .disputedAsGenus => true
  | .disputedUnqualifiedly => false
-- ethica:end genusEstablishmentHigherSuffices

/-- Genus-establishment conditions biject with `DisputeKind`, and a higher genus suffices only when
belonging is already agreed and genus-status alone is disputed (Τοπ. Δ.2). -/
theorem genus_establishment_condition_division :
    (∀ d, (genusEstablishmentCondition d).dispute = d) ∧
      (∀ c, genusEstablishmentCondition c.dispute = c) ∧
      Fintype.card GenusEstablishmentCondition = 2 ∧
      (∀ c : GenusEstablishmentCondition, c.higherGenusSuffices = true ↔ c = .disputedAsGenus) := by
  decide

/-- Where a differentia is wrongly placed (Τοπ. Δ.2). -/
inductive DifferentiaMisplacement where
  | asGenus
  | intoGenus
  | intoSpecies
  deriving DecidableEq, Fintype

/-- Where a genus is wrongly placed (Τοπ. Δ.2). -/
inductive GenusMisplacement where
  | intoSpecies
  | intoDifferentia
  | asDifferentia
  deriving DecidableEq, Fintype

/-- Structured differentiae of the six taxonomic misplacements (Τοπ. Δ.2). -/
inductive MisplacementDifferentiae where
  | differentiaPlaced (pos : DifferentiaMisplacement)
  | genusPlaced (pos : GenusMisplacement)
  deriving DecidableEq, Fintype

/-- The six misplacements among genus, species, and differentia in Τοπ. Δ.2 order. -/
inductive TaxonomicMisplacement where
  | differentiaAsGenus
  | differentiaIntoGenus
  | genusIntoSpecies
  | differentiaIntoSpecies
  | genusIntoDifferentia
  | genusAsDifferentia
  deriving DecidableEq, Fintype

def TaxonomicMisplacement.differentiae : TaxonomicMisplacement → MisplacementDifferentiae
  | .differentiaAsGenus => .differentiaPlaced .asGenus
  | .differentiaIntoGenus => .differentiaPlaced .intoGenus
  | .genusIntoSpecies => .genusPlaced .intoSpecies
  | .differentiaIntoSpecies => .differentiaPlaced .intoSpecies
  | .genusIntoDifferentia => .genusPlaced .intoDifferentia
  | .genusAsDifferentia => .genusPlaced .asDifferentia

/-- The Τοπ. Δ.2 division of the six genus/species/differentia misplacements. -/
-- ethica:begin taxonomicMisplacement
def taxonomicMisplacement : MisplacementDifferentiae → TaxonomicMisplacement
  | .differentiaPlaced .asGenus => .differentiaAsGenus
  | .differentiaPlaced .intoGenus => .differentiaIntoGenus
  | .genusPlaced .intoSpecies => .genusIntoSpecies
  | .differentiaPlaced .intoSpecies => .differentiaIntoSpecies
  | .genusPlaced .intoDifferentia => .genusIntoDifferentia
  | .genusPlaced .asDifferentia => .genusAsDifferentia
-- ethica:end taxonomicMisplacement

/-- Whether the misplacement involves a differentia (five of six; only `genusIntoSpecies` does not)
(Τοπ. Δ.2). -/
-- ethica:begin taxonomicMisplacementTouchesDifferentia
def TaxonomicMisplacement.touchesDifferentia : TaxonomicMisplacement → Bool
  | .differentiaAsGenus => true
  | .differentiaIntoGenus => true
  | .genusIntoSpecies => false
  | .differentiaIntoSpecies => true
  | .genusIntoDifferentia => true
  | .genusAsDifferentia => true
-- ethica:end taxonomicMisplacementTouchesDifferentia

/-- Taxonomic misplacements biject with `MisplacementDifferentiae`, and exactly five of the six
involve a differentia while `genusIntoSpecies` alone swaps genus and species (Τοπ. Δ.2). -/
theorem taxonomic_misplacement_division :
    (∀ d, (taxonomicMisplacement d).differentiae = d) ∧
      (∀ m, taxonomicMisplacement m.differentiae = m) ∧
      Fintype.card TaxonomicMisplacement = 6 ∧
      (∀ m : TaxonomicMisplacement, m.touchesDifferentia = false ↔ m = .genusIntoSpecies) := by
  decide

/-- Whether a predicate is applied properly or metaphorically (Τοπ. Δ.3). -/
inductive PredicationPropriety where
  | properlyPredicated
  | metaphoricallySaid
  deriving DecidableEq, Fintype

/-- Modes of predicating a putative genus in Τοπ. Δ.3 order. -/
inductive GenusPredicationMode where
  | proper
  | metaphorical
  deriving DecidableEq, Fintype

def GenusPredicationMode.propriety : GenusPredicationMode → PredicationPropriety
  | .proper => .properlyPredicated
  | .metaphorical => .metaphoricallySaid

/-- The Τοπ. Δ.3 division of proper vs metaphorical genus predication. -/
-- ethica:begin genusPredicationMode
def genusPredicationMode : PredicationPropriety → GenusPredicationMode
  | .properlyPredicated => .proper
  | .metaphoricallySaid => .metaphorical
-- ethica:end genusPredicationMode

/-- Whether the predication mode allows a genuine genus: only proper predication (Τοπ. Δ.3). -/
-- ethica:begin genusPredicationModeAdmitsGenus
def GenusPredicationMode.admitsGenus : GenusPredicationMode → Bool
  | .proper => true
  | .metaphorical => false
-- ethica:end genusPredicationModeAdmitsGenus

/-- Genus predication modes biject with `PredicationPropriety`, and only `proper` admits a genuine
genus (Τοπ. Δ.3). -/
theorem genus_predication_mode_division :
    (∀ p, (genusPredicationMode p).propriety = p) ∧
      (∀ m, genusPredicationMode m.propriety = m) ∧
      Fintype.card GenusPredicationMode = 2 ∧
      (∀ m : GenusPredicationMode, m.admitsGenus = true ↔ m = .proper) := by
  decide

/-- How an intermediate between contraries is designated (Τοπ. Δ.3). -/
inductive IntermediateDesignation where
  | byNegation
  | asSubject
  deriving DecidableEq, Fintype

/-- Modes of intermediate between contraries in Τοπ. Δ.3 order. -/
inductive IntermediateMode where
  | byNegation
  | asSubject
  deriving DecidableEq, Fintype

def IntermediateMode.designation : IntermediateMode → IntermediateDesignation
  | .byNegation => .byNegation
  | .asSubject => .asSubject

/-- The Τοπ. Δ.3 division of intermediate modes. -/
-- ethica:begin intermediateMode
def intermediateMode : IntermediateDesignation → IntermediateMode
  | .byNegation => .byNegation
  | .asSubject => .asSubject
-- ethica:end intermediateMode

/-- Intermediate modes biject with `IntermediateDesignation` (Τοπ. Δ.3). -/
theorem intermediate_mode_division :
    (∀ d, (intermediateMode d).designation = d) ∧
      (∀ m, intermediateMode m.designation = m) ∧
      Fintype.card IntermediateMode = 2 := by
  decide

/-- Condition under which contraries establish a genus (Τοπ. Δ.3). -/
inductive ContraryGenusCondition where
  | noContraryGenusContraryInSame
  | noContraryGenusIntermediateInSame
  | hasContraryGenusInContrary
  deriving DecidableEq, Fintype

/-- The three ways of establishing a genus from contraries in Τοπ. Δ.3 order. -/
inductive ContraryGenusEstablishment where
  | contraryInSame
  | intermediateInSame
  | contraryInContrary
  deriving DecidableEq, Fintype

def ContraryGenusEstablishment.condition : ContraryGenusEstablishment → ContraryGenusCondition
  | .contraryInSame => .noContraryGenusContraryInSame
  | .intermediateInSame => .noContraryGenusIntermediateInSame
  | .contraryInContrary => .hasContraryGenusInContrary

/-- The Τοπ. Δ.3 division of the three ways to establish a genus from contraries. -/
-- ethica:begin contraryGenusEstablishment
def contraryGenusEstablishment : ContraryGenusCondition → ContraryGenusEstablishment
  | .noContraryGenusContraryInSame => .contraryInSame
  | .noContraryGenusIntermediateInSame => .intermediateInSame
  | .hasContraryGenusInContrary => .contraryInContrary
-- ethica:end contraryGenusEstablishment

/-- Whether the establishment mode presupposes a contrary to the genus (Τοπ. Δ.3). -/
-- ethica:begin contraryGenusEstablishmentHasContrary
def ContraryGenusEstablishment.hasContraryGenus : ContraryGenusEstablishment → Bool
  | .contraryInSame => false
  | .intermediateInSame => false
  | .contraryInContrary => true
-- ethica:end contraryGenusEstablishmentHasContrary

/-- Contrary-genus establishment modes biject with `ContraryGenusCondition`, and only
`contraryInContrary` presupposes a contrary genus (Τοπ. Δ.3). -/
theorem contrary_genus_establishment_division :
    (∀ c, (contraryGenusEstablishment c).condition = c) ∧
      (∀ e, contraryGenusEstablishment e.condition = e) ∧
      Fintype.card ContraryGenusEstablishment = 3 ∧
      (∀ e : ContraryGenusEstablishment, e.hasContraryGenus = true ↔ e = .contraryInContrary) := by
  decide

/-- Relation tested when a species has a privative opposite (Τοπ. Δ.4). -/
inductive PrivationRelation where
  | privationInSameGenus
  | privationInPrivation
  deriving DecidableEq, Fintype

/-- Privation topoi for genus in Τοπ. Δ.4 order. -/
inductive PrivationGenusTopos where
  | inSameGenus
  | oppositeInOpposite
  deriving DecidableEq, Fintype

def PrivationGenusTopos.relation : PrivationGenusTopos → PrivationRelation
  | .inSameGenus => .privationInSameGenus
  | .oppositeInOpposite => .privationInPrivation

/-- The Τοπ. Δ.4 division of privation topoi for genus. -/
-- ethica:begin privationGenusTopos
def privationGenusTopos : PrivationRelation → PrivationGenusTopos
  | .privationInSameGenus => .inSameGenus
  | .privationInPrivation => .oppositeInOpposite
-- ethica:end privationGenusTopos

/-- Whether the privation topos also serves to establish a genus (uniquely one way, Τοπ. Δ.4). -/
-- ethica:begin privationGenusToposUsefulToEstablish
def PrivationGenusTopos.usefulToEstablish : PrivationGenusTopos → Bool
  | .inSameGenus => false
  | .oppositeInOpposite => true
-- ethica:end privationGenusToposUsefulToEstablish

/-- Privation genus topoi biject with `PrivationRelation`, and only `oppositeInOpposite` serves
to establish as well as refute (Τοπ. Δ.4). -/
theorem privation_genus_topos_division :
    (∀ r, (privationGenusTopos r).relation = r) ∧
      (∀ t, privationGenusTopos t.relation = t) ∧
      Fintype.card PrivationGenusTopos = 2 ∧
      (∀ t : PrivationGenusTopos, t.usefulToEstablish = true ↔ t = .oppositeInOpposite) := by
  decide

/-- Modality with which a relative inheres in its correlative (Τοπ. Δ.4). -/
inductive InherenceModality where
  | necessarilyIn
  | notNecessarilyButPossibly
  | simplyImpossible
  deriving DecidableEq, Fintype

/-- The three inherence modes of relatives in Τοπ. Δ.4 order. -/
inductive RelativeInherenceMode where
  | necessarily
  | possibly
  | impossible
  deriving DecidableEq, Fintype

def RelativeInherenceMode.modality : RelativeInherenceMode → InherenceModality
  | .necessarily => .necessarilyIn
  | .possibly => .notNecessarilyButPossibly
  | .impossible => .simplyImpossible

/-- The Τοπ. Δ.4 division of relative-inherence modes. -/
-- ethica:begin relativeInherenceMode
def relativeInherenceMode : InherenceModality → RelativeInherenceMode
  | .necessarilyIn => .necessarily
  | .notNecessarilyButPossibly => .possibly
  | .simplyImpossible => .impossible
-- ethica:end relativeInherenceMode

/-- Whether the relative is necessarily in or about its correlative (Τοπ. Δ.4). -/
-- ethica:begin relativeInherenceNecessary
def RelativeInherenceMode.isNecessary : RelativeInherenceMode → Bool
  | .necessarily => true
  | .possibly => false
  | .impossible => false
-- ethica:end relativeInherenceNecessary

/-- Whether the relative can be in its correlative (Τοπ. Δ.4). -/
-- ethica:begin relativeInherencePossible
def RelativeInherenceMode.isPossible : RelativeInherenceMode → Bool
  | .necessarily => true
  | .possibly => true
  | .impossible => false
-- ethica:end relativeInherencePossible

/-- Reconstructing relative-inherence mode from `(necessary, possible)`; `(true, false)` is
impossible (Τοπ. Δ.4). -/
-- ethica:begin relativeInherenceFromModality
def relativeInherenceFromModality : Bool × Bool → Option RelativeInherenceMode
  | (true, true) => some .necessarily
  | (false, true) => some .possibly
  | (false, false) => some .impossible
  | (true, false) => none
-- ethica:end relativeInherenceFromModality

/-- Relative-inherence modes biject with `InherenceModality`, necessity implies possibility,
`relativeInherenceFromModality` round-trips with `(isNecessary, isPossible)`, and it rejects
`(true, false)` alone (Τοπ. Δ.4). -/
theorem relative_inherence_mode_division :
    (∀ m, (relativeInherenceMode m).modality = m) ∧
      (∀ r, relativeInherenceMode r.modality = r) ∧
      Fintype.card RelativeInherenceMode = 3 ∧
      (∀ r : RelativeInherenceMode, r.isNecessary = true → r.isPossible = true) ∧
      (∀ r : RelativeInherenceMode,
        relativeInherenceFromModality (r.isNecessary, r.isPossible) = some r) ∧
      (∀ p : Bool × Bool, relativeInherenceFromModality p = none ↔ p = (true, false)) := by
  decide

/-- Direction of state/activity misplacement (Τοπ. Δ.5). -/
inductive ConfusionDirection where
  | stateIntoActivity
  | activityIntoState
  deriving DecidableEq, Fintype

/-- Confusion of state and activity in genus assignment in Τοπ. Δ.5 order. -/
inductive StateActivityConfusion where
  | stateIntoActivity
  | activityIntoState
  deriving DecidableEq, Fintype

def StateActivityConfusion.direction : StateActivityConfusion → ConfusionDirection
  | .stateIntoActivity => .stateIntoActivity
  | .activityIntoState => .activityIntoState

/-- The Τοπ. Δ.5 division of state/activity confusion. -/
-- ethica:begin stateActivityConfusion
def stateActivityConfusion : ConfusionDirection → StateActivityConfusion
  | .stateIntoActivity => .stateIntoActivity
  | .activityIntoState => .activityIntoState
-- ethica:end stateActivityConfusion

/-- State/activity confusion bijects with `ConfusionDirection` (Τοπ. Δ.5). -/
theorem state_activity_confusion_division :
    (∀ d, (stateActivityConfusion d).direction = d) ∧
      (∀ c, stateActivityConfusion c.direction = c) ∧
      Fintype.card StateActivityConfusion = 2 := by
  decide

/-- Valuation criterion with respect to capacity as genus (Τοπ. Δ.5). -/
inductive CapacityChoiceCriterion where
  | blameworthyOrAvoidable
  | choiceworthyForSelf
  | choiceworthyForOther
  deriving DecidableEq, Fintype

/-- Choiceworthiness ranks relative to capacity as genus in Τοπ. Δ.5 order. -/
inductive CapacityChoiceworthiness where
  | blameworthyOrAvoidable
  | honouredForSelf
  | choiceworthyForOther
  deriving DecidableEq, Fintype

def CapacityChoiceworthiness.criterion : CapacityChoiceworthiness → CapacityChoiceCriterion
  | .blameworthyOrAvoidable => .blameworthyOrAvoidable
  | .honouredForSelf => .choiceworthyForSelf
  | .choiceworthyForOther => .choiceworthyForOther

/-- The Τοπ. Δ.5 division of choiceworthiness relative to capacity as genus. -/
-- ethica:begin capacityChoiceworthiness
def capacityChoiceworthiness : CapacityChoiceCriterion → CapacityChoiceworthiness
  | .blameworthyOrAvoidable => .blameworthyOrAvoidable
  | .choiceworthyForSelf => .honouredForSelf
  | .choiceworthyForOther => .choiceworthyForOther
-- ethica:end capacityChoiceworthiness

/-- Whether the rank belongs among choiceworthy things (Τοπ. Δ.5). -/
-- ethica:begin capacityChoiceworthinessIsChoiceworthy
def CapacityChoiceworthiness.isChoiceworthy : CapacityChoiceworthiness → Bool
  | .blameworthyOrAvoidable => false
  | .honouredForSelf => true
  | .choiceworthyForOther => true
-- ethica:end capacityChoiceworthinessIsChoiceworthy

/-- Whether capacity (or the capable/productive) can be its genus: only what is choiceworthy for
another (Τοπ. Δ.5). -/
-- ethica:begin capacityChoiceworthinessAdmitsCapacity
def CapacityChoiceworthiness.admitsCapacityGenus : CapacityChoiceworthiness → Bool
  | .blameworthyOrAvoidable => false
  | .honouredForSelf => false
  | .choiceworthyForOther => true
-- ethica:end capacityChoiceworthinessAdmitsCapacity

/-- Choiceworthiness relative to capacity bijects with `CapacityChoiceCriterion`: admitting
capacity as genus implies being choiceworthy and holds uniquely for `choiceworthyForOther`
(Τοπ. Δ.5). -/
theorem capacity_choiceworthiness_division :
    (∀ c, (capacityChoiceworthiness c).criterion = c) ∧
      (∀ v, capacityChoiceworthiness v.criterion = v) ∧
      Fintype.card CapacityChoiceworthiness = 3 ∧
      (∀ v : CapacityChoiceworthiness,
        v.isChoiceworthy = true ↔ (v = .honouredForSelf ∨ v = .choiceworthyForOther)) ∧
      (∀ v : CapacityChoiceworthiness,
        v.admitsCapacityGenus = true ↔ v = .choiceworthyForOther) ∧
      (∀ v : CapacityChoiceworthiness,
        v.admitsCapacityGenus = true → v.isChoiceworthy = true) := by
  decide

/-- Relation of a putative genus to its subject species (Τοπ. Δ.6). -/
inductive SubjectRelation where
  | inSubject
  | saidOfSubject
  deriving DecidableEq, Fintype

/-- Modes of predication relative to the subject species in Τοπ. Δ.6 order. -/
inductive SubjectPredication where
  | inSubject
  | saidOfSubject
  deriving DecidableEq, Fintype

def SubjectPredication.relation : SubjectPredication → SubjectRelation
  | .inSubject => .inSubject
  | .saidOfSubject => .saidOfSubject

/-- The Τοπ. Δ.6 division of in-subject vs said-of-subject predication. -/
-- ethica:begin subjectPredication
def subjectPredication : SubjectRelation → SubjectPredication
  | .inSubject => .inSubject
  | .saidOfSubject => .saidOfSubject
-- ethica:end subjectPredication

/-- Whether the predication mode allows a genus: only said-of-subject (Τοπ. Δ.6). -/
-- ethica:begin subjectPredicationAdmitsGenus
def SubjectPredication.admitsGenus : SubjectPredication → Bool
  | .inSubject => false
  | .saidOfSubject => true
-- ethica:end subjectPredicationAdmitsGenus

/-- Subject-predication modes biject with `SubjectRelation`, and only `saidOfSubject` admits a
genus (Τοπ. Δ.6). -/
theorem subject_predication_division :
    (∀ r, (subjectPredication r).relation = r) ∧
      (∀ p, subjectPredication p.relation = p) ∧
      Fintype.card SubjectPredication = 2 ∧
      (∀ p : SubjectPredication, p.admitsGenus = true ↔ p = .saidOfSubject) := by
  decide

/-- Form of more-and-less examination for a genus (Τοπ. Δ.6). -/
inductive DegreeExamination where
  | admitsMore
  | mutualComparison
  deriving DecidableEq, Fintype

/-- The two modes of more-and-less genus inquiry in Τοπ. Δ.6 order. -/
inductive GenusMoreAndLess where
  | admitsMore
  | mutualComparison
  deriving DecidableEq, Fintype

def GenusMoreAndLess.examination : GenusMoreAndLess → DegreeExamination
  | .admitsMore => .admitsMore
  | .mutualComparison => .mutualComparison

/-- The Τοπ. Δ.6 division of more-and-less genus inquiry. -/
-- ethica:begin genusMoreAndLess
def genusMoreAndLess : DegreeExamination → GenusMoreAndLess
  | .admitsMore => .admitsMore
  | .mutualComparison => .mutualComparison
-- ethica:end genusMoreAndLess

/-- Whether the more-and-less inquiry also serves to establish a genus (Τοπ. Δ.6). -/
-- ethica:begin genusMoreAndLessUsefulToEstablish
def GenusMoreAndLess.usefulToEstablish : GenusMoreAndLess → Bool
  | .admitsMore => false
  | .mutualComparison => true
-- ethica:end genusMoreAndLessUsefulToEstablish

/-- More-and-less genus inquiries biject with `DegreeExamination`, and only `mutualComparison`
serves to establish as well as refute (Τοπ. Δ.6). -/
theorem genus_more_and_less_division :
    (∀ e, (genusMoreAndLess e).examination = e) ∧
      (∀ q, genusMoreAndLess q.examination = q) ∧
      Fintype.card GenusMoreAndLess = 2 ∧
      (∀ q : GenusMoreAndLess, q.usefulToEstablish = true ↔ q = .mutualComparison) := by
  decide

/-- Criterion separating genus from differentia (Τοπ. Δ.6). -/
inductive SeparationCriterion where
  | predicationScope
  | whatItIsAccount
  | qualityOfGenus
  deriving DecidableEq, Fintype

/-- The three criteria separating genus from differentia in Τοπ. Δ.6 order. -/
inductive GenusDifferentiaCriterion where
  | widerExtension
  | whatItIsAnswer
  | qualityOfGenus
  deriving DecidableEq, Fintype

def GenusDifferentiaCriterion.criterion : GenusDifferentiaCriterion → SeparationCriterion
  | .widerExtension => .predicationScope
  | .whatItIsAnswer => .whatItIsAccount
  | .qualityOfGenus => .qualityOfGenus

/-- The Τοπ. Δ.6 division of genus/differentia separation criteria. -/
-- ethica:begin genusDifferentiaCriterion
def genusDifferentiaCriterion : SeparationCriterion → GenusDifferentiaCriterion
  | .predicationScope => .widerExtension
  | .whatItIsAccount => .whatItIsAnswer
  | .qualityOfGenus => .qualityOfGenus
-- ethica:end genusDifferentiaCriterion

/-- Genus/differentia separation criteria biject with `SeparationCriterion` (Τοπ. Δ.6). -/
theorem genus_differentia_criterion_division :
    (∀ c, (genusDifferentiaCriterion c).criterion = c) ∧
      (∀ s, genusDifferentiaCriterion s.criterion = s) ∧
      Fintype.card GenusDifferentiaCriterion = 3 := by
  decide

/-! ## Property divisions (Τοπ. Ε.1-9) -/

/-- Criterion defining each kind of property (Τοπ. Ε.1). -/
inductive PropertyCriterion where
  | againstAll
  | againstDefiniteOther
  | atAllTimes
  | atSomeTime
  deriving DecidableEq, Fintype

/-- The four kinds of property in Τοπ. Ε.1 exposition order. -/
inductive PropertyKind where
  | perSe
  | relative
  | permanent
  | temporary
  deriving DecidableEq, Fintype

def PropertyKind.criterion : PropertyKind → PropertyCriterion
  | .perSe => .againstAll
  | .relative => .againstDefiniteOther
  | .permanent => .atAllTimes
  | .temporary => .atSomeTime

/-- The Τοπ. Ε.1 division of the four kinds of property. -/
-- ethica:begin propertyKind
def propertyKind : PropertyCriterion → PropertyKind
  | .againstAll => .perSe
  | .againstDefiniteOther => .relative
  | .atAllTimes => .permanent
  | .atSomeTime => .temporary
-- ethica:end propertyKind

/-- Whether the property kind is most dialectical (all except `temporary`, Τοπ. Ε.1). -/
-- ethica:begin propertyKindMostDialectical
def PropertyKind.mostDialectical : PropertyKind → Bool
  | .perSe => true
  | .relative => true
  | .permanent => true
  | .temporary => false
-- ethica:end propertyKindMostDialectical

/-- The four kinds of property biject with `PropertyCriterion`, and `temporary` alone is not among
the most dialectical kinds (Τοπ. Ε.1). -/
theorem property_kind_division :
    (∀ c, (propertyKind c).criterion = c) ∧
      (∀ k, propertyKind k.criterion = k) ∧
      Fintype.card PropertyKind = 4 ∧
      (∀ k : PropertyKind, k.mostDialectical = false ↔ k = .temporary) := by
  decide

/-- Shape of a relative-property assignment (Τοπ. Ε.1). -/
inductive RelativeAssignmentShape where
  | oneSided
  | bothWays
  deriving DecidableEq, Fintype

/-- Relative-property problem counts in Τοπ. Ε.1 order. -/
inductive RelativePropertyProblem where
  | twoProblems
  | fourProblems
  deriving DecidableEq, Fintype

def RelativePropertyProblem.shape : RelativePropertyProblem → RelativeAssignmentShape
  | .twoProblems => .oneSided
  | .fourProblems => .bothWays

/-- The Τοπ. Ε.1 division of relative-property problems. -/
-- ethica:begin relativePropertyProblem
def relativePropertyProblem : RelativeAssignmentShape → RelativePropertyProblem
  | .oneSided => .twoProblems
  | .bothWays => .fourProblems
-- ethica:end relativePropertyProblem

/-- Exact number of dialectical problems yielded: 2 or 4 (Τοπ. Ε.1). -/
-- ethica:begin relativePropertyProblemCount
def RelativePropertyProblem.problemCount : RelativePropertyProblem → Nat
  | .twoProblems => 2
  | .fourProblems => 4
-- ethica:end relativePropertyProblemCount

/-- Relative-property problems biject with `RelativeAssignmentShape` and yield exactly 2 or 4
problems (Τοπ. Ε.1). -/
theorem relative_property_problem_division :
    (∀ s, (relativePropertyProblem s).shape = s) ∧
      (∀ p, relativePropertyProblem p.shape = p) ∧
      Fintype.card RelativePropertyProblem = 2 ∧
      (∀ p : RelativePropertyProblem, p.problemCount = 2 ↔ p = .twoProblems) ∧
      (∀ p : RelativePropertyProblem, p.problemCount = 4 ↔ p = .fourProblems) := by
  decide

/-- Mode in which a property fails to be rendered through more known terms (Τοπ. Ε.2). -/
inductive ObscurityMode where
  | propertyLessKnown
  | belongingNotMoreKnown
  deriving DecidableEq, Fintype

/-- The two modes of not-more-known property rendering in Τοπ. Ε.2 order. -/
inductive NotMoreKnownMode where
  | lessKnownThanSubject
  | belongingNotMoreKnown
  deriving DecidableEq, Fintype

def NotMoreKnownMode.mode : NotMoreKnownMode → ObscurityMode
  | .lessKnownThanSubject => .propertyLessKnown
  | .belongingNotMoreKnown => .belongingNotMoreKnown

/-- The Τοπ. Ε.2 division of not-more-known property rendering. -/
-- ethica:begin notMoreKnownMode
def notMoreKnownMode : ObscurityMode → NotMoreKnownMode
  | .propertyLessKnown => .lessKnownThanSubject
  | .belongingNotMoreKnown => .belongingNotMoreKnown
-- ethica:end notMoreKnownMode

/-- Not-more-known property modes biject with `ObscurityMode` (Τοπ. Ε.2). -/
theorem not_more_known_mode_division :
    (∀ m, (notMoreKnownMode m).mode = m) ∧
      (∀ n, notMoreKnownMode n.mode = n) ∧
      Fintype.card NotMoreKnownMode = 2 := by
  decide

/-- Cause of saying the same thing repeatedly in a property (Τοπ. Ε.2). -/
inductive RepetitionCause where
  | sameNameRepeated
  | accountForName
  deriving DecidableEq, Fintype

/-- The two ways of repeating the same term in a property in Τοπ. Ε.2 order. -/
inductive RepetitionMode where
  | byName
  | bySubstitutingAccount
  deriving DecidableEq, Fintype

def RepetitionMode.cause : RepetitionMode → RepetitionCause
  | .byName => .sameNameRepeated
  | .bySubstitutingAccount => .accountForName

/-- The Τοπ. Ε.2 division of repetition modes in a property. -/
-- ethica:begin repetitionMode
def repetitionMode : RepetitionCause → RepetitionMode
  | .sameNameRepeated => .byName
  | .accountForName => .bySubstitutingAccount
-- ethica:end repetitionMode

/-- Repetition modes biject with `RepetitionCause` (Τοπ. Ε.2). -/
theorem repetition_mode_division :
    (∀ c, (repetitionMode c).cause = c) ∧
      (∀ r, repetitionMode r.cause = r) ∧
      Fintype.card RepetitionMode = 2 := by
  decide

/-- Reason why using the subject or one of its own items fails to make a property more known
(Τοπ. Ε.3). -/
inductive SelfUseReason where
  | equallyUnknown
  | posterior
  deriving DecidableEq, Fintype

/-- Using the subject itself or one of its own items in Τοπ. Ε.3 order. -/
inductive SelfUseProperty where
  | subjectItself
  | oneOfItsOwn
  deriving DecidableEq, Fintype

def SelfUseProperty.reason : SelfUseProperty → SelfUseReason
  | .subjectItself => .equallyUnknown
  | .oneOfItsOwn => .posterior

/-- The Τοπ. Ε.3 division of self-use vs posterior-use in property rendering. -/
-- ethica:begin selfUseProperty
def selfUseProperty : SelfUseReason → SelfUseProperty
  | .equallyUnknown => .subjectItself
  | .posterior => .oneOfItsOwn
-- ethica:end selfUseProperty

/-- Self-use property defects biject with `SelfUseReason` (Τοπ. Ε.3). -/
theorem self_use_property_division :
    (∀ r, (selfUseProperty r).reason = r) ∧
      (∀ s, selfUseProperty s.reason = s) ∧
      Fintype.card SelfUseProperty = 2 := by
  decide

/-- Epistemic condition of a perceptible or non-perceptible property (Τοπ. Ε.3). -/
inductive PerceptionCondition where
  | perceptibleOnlyContingent
  | notManifestByPerception
  | perceptibleNecessarilyAlways
  deriving DecidableEq, Fintype

/-- Perceptible-property evaluation cases in Τοπ. Ε.3 order. -/
inductive PerceptibleProperty where
  | perceptibleNotNecessarilyAlways
  | notManifestByPerception
  | perceptibleNecessarilyAlways
  deriving DecidableEq, Fintype

def PerceptibleProperty.condition : PerceptibleProperty → PerceptionCondition
  | .perceptibleNotNecessarilyAlways => .perceptibleOnlyContingent
  | .notManifestByPerception => .notManifestByPerception
  | .perceptibleNecessarilyAlways => .perceptibleNecessarilyAlways

/-- The Τοπ. Ε.3 division of perceptible properties. -/
-- ethica:begin perceptibleProperty
def perceptibleProperty : PerceptionCondition → PerceptibleProperty
  | .perceptibleOnlyContingent => .perceptibleNotNecessarilyAlways
  | .notManifestByPerception => .notManifestByPerception
  | .perceptibleNecessarilyAlways => .perceptibleNecessarilyAlways
-- ethica:end perceptibleProperty

/-- Whether the property is well rendered under the perception test (Τοπ. Ε.3). -/
-- ethica:begin perceptiblePropertyWellRendered
def PerceptibleProperty.wellRendered : PerceptibleProperty → Bool
  | .perceptibleNotNecessarilyAlways => false
  | .notManifestByPerception => true
  | .perceptibleNecessarilyAlways => true
-- ethica:end perceptiblePropertyWellRendered

/-- Perceptible properties biject with `PerceptionCondition`, and only contingent
perception-only properties fail `wellRendered` (Τοπ. Ε.3). -/
theorem perceptible_property_division :
    (∀ c, (perceptibleProperty c).condition = c) ∧
      (∀ p, perceptibleProperty p.condition = p) ∧
      Fintype.card PerceptibleProperty = 3 ∧
      (∀ p : PerceptibleProperty, p.wellRendered = false ↔ p = .perceptibleNotNecessarilyAlways) := by
  decide

/-- Direction of property assignment between subject and attribute in subject (Τοπ. Ε.4). -/
inductive PropertySubjectDirection where
  | subjectAsProperty
  | inSubjectAsProperty
  deriving DecidableEq, Fintype

/-- Ordering of subject vs attribute-in-subject in Τοπ. Ε.4 order. -/
inductive PropertySubjectOrder where
  | subjectOfInSubject
  | inSubjectOfSubject
  deriving DecidableEq, Fintype

def PropertySubjectOrder.direction : PropertySubjectOrder → PropertySubjectDirection
  | .subjectOfInSubject => .subjectAsProperty
  | .inSubjectOfSubject => .inSubjectAsProperty

/-- The Τοπ. Ε.4 division of subject vs in-subject property assignment. -/
-- ethica:begin propertySubjectOrder
def propertySubjectOrder : PropertySubjectDirection → PropertySubjectOrder
  | .subjectAsProperty => .subjectOfInSubject
  | .inSubjectAsProperty => .inSubjectOfSubject
-- ethica:end propertySubjectOrder

/-- Whether the direction admits a genuine property (Τοπ. Ε.4). -/
-- ethica:begin propertySubjectOrderAdmits
def PropertySubjectOrder.admitsProperty : PropertySubjectOrder → Bool
  | .subjectOfInSubject => false
  | .inSubjectOfSubject => true
-- ethica:end propertySubjectOrderAdmits

/-- Property-subject orders biject with `PropertySubjectDirection`, and only `inSubjectOfSubject`
admits a property (Τοπ. Ε.4). -/
theorem property_subject_order_division :
    (∀ d, (propertySubjectOrder d).direction = d) ∧
      (∀ o, propertySubjectOrder o.direction = o) ∧
      Fintype.card PropertySubjectOrder = 2 ∧
      (∀ o : PropertySubjectOrder, o.admitsProperty = true ↔ o = .inSubjectOfSubject) := by
  decide

/-- Temporal coincidence of property and subject (Τοπ. Ε.4). -/
inductive TemporalCoincidence where
  | posteriorToName
  | priorToName
  | simultaneousNecessarilyAlways
  deriving DecidableEq, Fintype

/-- Temporal ordering of property relative to subject in Τοπ. Ε.4 order. -/
inductive PropertyTemporalOrder where
  | posterior
  | prior
  | simultaneousNecessarilyAlways
  deriving DecidableEq, Fintype

def PropertyTemporalOrder.coincidence : PropertyTemporalOrder → TemporalCoincidence
  | .posterior => .posteriorToName
  | .prior => .priorToName
  | .simultaneousNecessarilyAlways => .simultaneousNecessarilyAlways

/-- The Τοπ. Ε.4 division of property temporal order. -/
-- ethica:begin propertyTemporalOrder
def propertyTemporalOrder : TemporalCoincidence → PropertyTemporalOrder
  | .posteriorToName => .posterior
  | .priorToName => .prior
  | .simultaneousNecessarilyAlways => .simultaneousNecessarilyAlways
-- ethica:end propertyTemporalOrder

/-- Whether the temporal order admits a permanent property (Τοπ. Ε.4). -/
-- ethica:begin propertyTemporalOrderAdmitsAlways
def PropertyTemporalOrder.admitsPermanentProperty : PropertyTemporalOrder → Bool
  | .posterior => false
  | .prior => false
  | .simultaneousNecessarilyAlways => true
-- ethica:end propertyTemporalOrderAdmitsAlways

/-- Property temporal orders biject with `TemporalCoincidence`, and only
`simultaneousNecessarilyAlways` admits a permanent property (Τοπ. Ε.4). -/
theorem property_temporal_order_division :
    (∀ c, (propertyTemporalOrder c).coincidence = c) ∧
      (∀ t, propertyTemporalOrder t.coincidence = t) ∧
      Fintype.card PropertyTemporalOrder = 3 ∧
      (∀ t : PropertyTemporalOrder,
        t.admitsPermanentProperty = true ↔ t = .simultaneousNecessarilyAlways) := by
  decide

/-- The ten modes of qualifying a property in Τοπ. Ε.5 order. -/
inductive PropertyQualification where
  | byNature
  | actuallyBelonging
  | specifically
  | unqualifiedly
  | throughAnother
  | primarily
  | byPossessing
  | byBeingPossessed
  | byBeingPartakenOf
  | byPartaking
  deriving DecidableEq, Fintype

/-- All ten property qualifications in Τοπ. Ε.5 order. -/
-- ethica:begin allPropertyQualifications
def allPropertyQualifications : List PropertyQualification :=
  [ .byNature
  , .actuallyBelonging
  , .specifically
  , .unqualifiedly
  , .throughAnother
  , .primarily
  , .byPossessing
  , .byBeingPossessed
  , .byBeingPartakenOf
  , .byPartaking
  ]
-- ethica:end allPropertyQualifications

/-- The ten property qualifications list has length 10, no duplicates, and exhausts
`PropertyQualification` (Τοπ. Ε.5). -/
theorem property_qualification_catalogue :
    allPropertyQualifications.length = 10 ∧
      allPropertyQualifications.Nodup ∧
      Fintype.card PropertyQualification = 10 := by
  decide

/-- Truth over whole and part for a homoeomerous property (Τοπ. Ε.5). -/
inductive HomoeomerousCondition where
  | wholeOnly
  | partOnly
  | wholeAndPart
  deriving DecidableEq, Fintype

/-- Homoeomerous property relations in Τοπ. Ε.5 order. -/
inductive HomoeomerousProperty where
  | wholeNotPart
  | partNotWhole
  | eachAndWhole
  deriving DecidableEq, Fintype

def HomoeomerousProperty.condition : HomoeomerousProperty → HomoeomerousCondition
  | .wholeNotPart => .wholeOnly
  | .partNotWhole => .partOnly
  | .eachAndWhole => .wholeAndPart

/-- The Τοπ. Ε.5 division of homoeomerous property relations. -/
-- ethica:begin homoeomerousProperty
def homoeomerousProperty : HomoeomerousCondition → HomoeomerousProperty
  | .wholeOnly => .wholeNotPart
  | .partOnly => .partNotWhole
  | .wholeAndPart => .eachAndWhole
-- ethica:end homoeomerousProperty

/-- Whether the proposed property holds of the whole (Τοπ. Ε.5). -/
-- ethica:begin homoeomerousPropertyWhole
def HomoeomerousProperty.holdsOfWhole : HomoeomerousProperty → Bool
  | .wholeNotPart => true
  | .partNotWhole => false
  | .eachAndWhole => true
-- ethica:end homoeomerousPropertyWhole

/-- Whether the proposed property holds of a part (Τοπ. Ε.5). -/
-- ethica:begin homoeomerousPropertyPart
def HomoeomerousProperty.holdsOfPart : HomoeomerousProperty → Bool
  | .wholeNotPart => false
  | .partNotWhole => true
  | .eachAndWhole => true
-- ethica:end homoeomerousPropertyPart

/-- Whether the homoeomerous test admits a property (Τοπ. Ε.5). -/
-- ethica:begin homoeomerousPropertyAdmits
def HomoeomerousProperty.admitsProperty : HomoeomerousProperty → Bool
  | .wholeNotPart => false
  | .partNotWhole => false
  | .eachAndWhole => true
-- ethica:end homoeomerousPropertyAdmits

/-- Homoeomerous property relations biject with `HomoeomerousCondition`, and `admitsProperty`
equals `holdsOfWhole && holdsOfPart` (uniquely `eachAndWhole`, Τοπ. Ε.5). -/
theorem homoeomerous_property_division :
    (∀ c, (homoeomerousProperty c).condition = c) ∧
      (∀ h, homoeomerousProperty h.condition = h) ∧
      Fintype.card HomoeomerousProperty = 3 ∧
      (∀ h : HomoeomerousProperty, h.admitsProperty = (h.holdsOfWhole && h.holdsOfPart)) ∧
      (∀ h : HomoeomerousProperty, h.admitsProperty = true ↔ h = .eachAndWhole) := by
  decide

/-- Scope of contradiction in affirmation/negation property topoi (Τοπ. Ε.6). -/
inductive ContradictionScope where
  | predicatesOnly
  | predicatesAndSubjects
  | subjectsOnly
  deriving DecidableEq, Fintype

/-- The three affirmation/negation property topoi in Τοπ. Ε.6 order. -/
inductive AffirmationNegationTopos where
  | fromPredicatesAlone
  | fromPredicatesAndSubjects
  | fromSubjectsAlone
  deriving DecidableEq, Fintype

def AffirmationNegationTopos.scope : AffirmationNegationTopos → ContradictionScope
  | .fromPredicatesAlone => .predicatesOnly
  | .fromPredicatesAndSubjects => .predicatesAndSubjects
  | .fromSubjectsAlone => .subjectsOnly

/-- The Τοπ. Ε.6 division of affirmation/negation property topoi. -/
-- ethica:begin affirmationNegationTopos
def affirmationNegationTopos : ContradictionScope → AffirmationNegationTopos
  | .predicatesOnly => .fromPredicatesAlone
  | .predicatesAndSubjects => .fromPredicatesAndSubjects
  | .subjectsOnly => .fromSubjectsAlone
-- ethica:end affirmationNegationTopos

/-- Whether the affirmation/negation topos truly serves to establish a property (uniquely the
second; the third's constructive form is explicitly false, Τοπ. Ε.6). -/
-- ethica:begin affirmationNegationUsefulToEstablish
def AffirmationNegationTopos.usefulToEstablish : AffirmationNegationTopos → Bool
  | .fromPredicatesAlone => false
  | .fromPredicatesAndSubjects => true
  | .fromSubjectsAlone => false
-- ethica:end affirmationNegationUsefulToEstablish

/-- Affirmation/negation property topoi biject with `ContradictionScope`, and only
`fromPredicatesAndSubjects` truly serves to establish (Τοπ. Ε.6). -/
theorem affirmation_negation_topos_division :
    (∀ s, (affirmationNegationTopos s).scope = s) ∧
      (∀ t, affirmationNegationTopos t.scope = t) ∧
      Fintype.card AffirmationNegationTopos = 3 ∧
      (∀ t : AffirmationNegationTopos,
        t.usefulToEstablish = true ↔ t = .fromPredicatesAndSubjects) := by
  decide

/-- Comparison form for similarly-related vs alike-related property topoi (Τοπ. Ε.7). -/
inductive RelationalComparison where
  | proportionalPairs
  | oneToMany
  deriving DecidableEq, Fintype

/-- Similarly-related vs alike-related property topoi in Τοπ. Ε.7 order. -/
inductive SimilarlyOrAlikeRelated where
  | similarlyRelated
  | alikeRelated
  deriving DecidableEq, Fintype

def SimilarlyOrAlikeRelated.comparison : SimilarlyOrAlikeRelated → RelationalComparison
  | .similarlyRelated => .proportionalPairs
  | .alikeRelated => .oneToMany

/-- The Τοπ. Ε.7 division of similarly-related vs alike-related property topoi. -/
-- ethica:begin similarlyOrAlikeRelated
def similarlyOrAlikeRelated : RelationalComparison → SimilarlyOrAlikeRelated
  | .proportionalPairs => .similarlyRelated
  | .oneToMany => .alikeRelated
-- ethica:end similarlyOrAlikeRelated

/-- Whether the topos serves to establish a property: only `similarlyRelated` (Τοπ. Ε.7). -/
-- ethica:begin similarlyOrAlikeUsefulToEstablish
def SimilarlyOrAlikeRelated.usefulToEstablish : SimilarlyOrAlikeRelated → Bool
  | .similarlyRelated => true
  | .alikeRelated => false
-- ethica:end similarlyOrAlikeUsefulToEstablish

/-- Similarly- vs alike-related property topoi biject with `RelationalComparison`, and only
`similarlyRelated` serves to establish (Τοπ. Ε.7). -/
theorem similarly_or_alike_related_division :
    (∀ c, (similarlyOrAlikeRelated c).comparison = c) ∧
      (∀ r, similarlyOrAlikeRelated r.comparison = r) ∧
      Fintype.card SimilarlyOrAlikeRelated = 2 ∧
      (∀ r : SimilarlyOrAlikeRelated, r.usefulToEstablish = true ↔ r = .similarlyRelated) := by
  decide

/-- Ontological phase across which property-status transfers (Τοπ. Ε.7). -/
inductive OntologicalPhase where
  | being
  | becoming
  | perishing
  deriving DecidableEq, Fintype

/-- Being, becoming, and perishing property transfer modes in Τοπ. Ε.7 order. -/
inductive BeingBecomingPerishing where
  | inBeing
  | inBecoming
  | inPerishing
  deriving DecidableEq, Fintype

def BeingBecomingPerishing.phase : BeingBecomingPerishing → OntologicalPhase
  | .inBeing => .being
  | .inBecoming => .becoming
  | .inPerishing => .perishing

/-- The Τοπ. Ε.7 division of being, becoming, and perishing transfer modes. -/
-- ethica:begin beingBecomingPerishing
def beingBecomingPerishing : OntologicalPhase → BeingBecomingPerishing
  | .being => .inBeing
  | .becoming => .inBecoming
  | .perishing => .inPerishing
-- ethica:end beingBecomingPerishing

/-- Being, becoming, and perishing transfer modes biject with `OntologicalPhase` (Τοπ. Ε.7). -/
theorem being_becoming_perishing_division :
    (∀ p, (beingBecomingPerishing p).phase = p) ∧
      (∀ b, beingBecomingPerishing b.phase = b) ∧
      Fintype.card BeingBecomingPerishing = 3 := by
  decide

/-- Comparison form of the four more-and-less property topoi (Τοπ. Ε.8). -/
inductive PropertyDegreeComparison where
  | degreesOfSame
  | twoToTwo
  | oneToManySubjects
  | manyToOneSubject
  deriving DecidableEq, Fintype

/-- The four more-and-less property topoi in Τοπ. Ε.8 order. -/
inductive MoreAndLessPropertyTopos where
  | degreesOfSame
  | moreAcrossPairs
  | onePredicateAcrossSubjects
  | multiplePredicatesOfSubject
  deriving DecidableEq, Fintype

def MoreAndLessPropertyTopos.comparison : MoreAndLessPropertyTopos → PropertyDegreeComparison
  | .degreesOfSame => .degreesOfSame
  | .moreAcrossPairs => .twoToTwo
  | .onePredicateAcrossSubjects => .oneToManySubjects
  | .multiplePredicatesOfSubject => .manyToOneSubject

/-- The Τοπ. Ε.8 division of the four more-and-less property topoi. -/
-- ethica:begin moreAndLessPropertyTopos
def moreAndLessPropertyTopos : PropertyDegreeComparison → MoreAndLessPropertyTopos
  | .degreesOfSame => .degreesOfSame
  | .twoToTwo => .moreAcrossPairs
  | .oneToManySubjects => .onePredicateAcrossSubjects
  | .manyToOneSubject => .multiplePredicatesOfSubject
-- ethica:end moreAndLessPropertyTopos

/-- Whether the more-and-less property topos serves to establish: all except the third
(`onePredicateAcrossSubjects`, Τοπ. Ε.8). -/
-- ethica:begin moreAndLessPropertyUsefulToEstablish
def MoreAndLessPropertyTopos.usefulToEstablish : MoreAndLessPropertyTopos → Bool
  | .degreesOfSame => true
  | .moreAcrossPairs => true
  | .onePredicateAcrossSubjects => false
  | .multiplePredicatesOfSubject => true
-- ethica:end moreAndLessPropertyUsefulToEstablish

/-- More-and-less property topoi biject with `PropertyDegreeComparison`, and
`onePredicateAcrossSubjects` alone cannot establish (Τοπ. Ε.8). -/
theorem more_and_less_property_topos_division :
    (∀ c, (moreAndLessPropertyTopos c).comparison = c) ∧
      (∀ t, moreAndLessPropertyTopos t.comparison = t) ∧
      Fintype.card MoreAndLessPropertyTopos = 4 ∧
      (∀ t : MoreAndLessPropertyTopos,
        t.usefulToEstablish = false ↔ t = .onePredicateAcrossSubjects) := by
  decide

/-- Comparison form of the three similarly-belonging property topoi (Τοπ. Ε.8). -/
inductive SimilarBelongingComparison where
  | twoToTwo
  | manyToOneSubject
  | oneToManySubjects
  deriving DecidableEq, Fintype

/-- The three similarly-belonging property topoi in Τοπ. Ε.8 order. -/
inductive SimilarlyBelongingTopos where
  | twoToTwo
  | multiplePredicatesOfSubject
  | onePredicateAcrossSubjects
  deriving DecidableEq, Fintype

def SimilarlyBelongingTopos.comparison : SimilarlyBelongingTopos → SimilarBelongingComparison
  | .twoToTwo => .twoToTwo
  | .multiplePredicatesOfSubject => .manyToOneSubject
  | .onePredicateAcrossSubjects => .oneToManySubjects

/-- The Τοπ. Ε.8 division of the three similarly-belonging property topoi. -/
-- ethica:begin similarlyBelongingTopos
def similarlyBelongingTopos : SimilarBelongingComparison → SimilarlyBelongingTopos
  | .twoToTwo => .twoToTwo
  | .manyToOneSubject => .multiplePredicatesOfSubject
  | .oneToManySubjects => .onePredicateAcrossSubjects
-- ethica:end similarlyBelongingTopos

/-- Whether the similarly-belonging topos serves to establish: the first two, not the third
(`onePredicateAcrossSubjects`, Τοπ. Ε.8). -/
-- ethica:begin similarlyBelongingUsefulToEstablish
def SimilarlyBelongingTopos.usefulToEstablish : SimilarlyBelongingTopos → Bool
  | .twoToTwo => true
  | .multiplePredicatesOfSubject => true
  | .onePredicateAcrossSubjects => false
-- ethica:end similarlyBelongingUsefulToEstablish

/-- Similarly-belonging property topoi biject with `SimilarBelongingComparison`, and
`onePredicateAcrossSubjects` alone cannot establish (Τοπ. Ε.8). -/
theorem similarly_belonging_topos_division :
    (∀ c, (similarlyBelongingTopos c).comparison = c) ∧
      (∀ t, similarlyBelongingTopos t.comparison = t) ∧
      Fintype.card SimilarlyBelongingTopos = 3 ∧
      (∀ t : SimilarlyBelongingTopos,
        t.usefulToEstablish = false ↔ t = .onePredicateAcrossSubjects) := by
  decide

/-- Basis separating similarly-related from similarly-belonging topoi (Τοπ. Ε.8). -/
inductive LikenessBasis where
  | byAnalogy
  | fromBelonging
  deriving DecidableEq, Fintype

/-- Similarly-related vs similarly-belonging topoi in Τοπ. Ε.8 order. -/
inductive SimilarlyRelatedVsBelonging where
  | similarlyRelated
  | similarlyBelonging
  deriving DecidableEq, Fintype

def SimilarlyRelatedVsBelonging.basis : SimilarlyRelatedVsBelonging → LikenessBasis
  | .similarlyRelated => .byAnalogy
  | .similarlyBelonging => .fromBelonging

/-- The Τοπ. Ε.8 division contrasting similarly-related vs similarly-belonging topoi. -/
-- ethica:begin similarlyRelatedVsBelonging
def similarlyRelatedVsBelonging : LikenessBasis → SimilarlyRelatedVsBelonging
  | .byAnalogy => .similarlyRelated
  | .fromBelonging => .similarlyBelonging
-- ethica:end similarlyRelatedVsBelonging

/-- Similarly-related vs similarly-belonging topoi biject with `LikenessBasis` (Τοπ. Ε.8). -/
theorem similarly_related_vs_belonging_division :
    (∀ b, (similarlyRelatedVsBelonging b).basis = b) ∧
      (∀ s, similarlyRelatedVsBelonging s.basis = s) ∧
      Fintype.card SimilarlyRelatedVsBelonging = 2 := by
  decide

/-- Target of a property rendered in potentiality (Τοπ. Ε.9). -/
inductive PotentialityTarget where
  | toNonBeingImpossible
  | toBeing
  | toNonBeingPossible
  deriving DecidableEq, Fintype

/-- Potentiality-property cases in Τοπ. Ε.9 order. -/
inductive PotentialProperty where
  | toNonBeingImpossible
  | toBeing
  | toNonBeingPossible
  deriving DecidableEq, Fintype

def PotentialProperty.target : PotentialProperty → PotentialityTarget
  | .toNonBeingImpossible => .toNonBeingImpossible
  | .toBeing => .toBeing
  | .toNonBeingPossible => .toNonBeingPossible

/-- The Τοπ. Ε.9 division of potentiality properties. -/
-- ethica:begin potentialProperty
def potentialProperty : PotentialityTarget → PotentialProperty
  | .toNonBeingImpossible => .toNonBeingImpossible
  | .toBeing => .toBeing
  | .toNonBeingPossible => .toNonBeingPossible
-- ethica:end potentialProperty

/-- Whether the potentiality assignment admits a property (Τοπ. Ε.9). -/
-- ethica:begin potentialPropertyAdmits
def PotentialProperty.admitsProperty : PotentialProperty → Bool
  | .toNonBeingImpossible => false
  | .toBeing => true
  | .toNonBeingPossible => true
-- ethica:end potentialPropertyAdmits

/-- Potentiality properties biject with `PotentialityTarget`, and only `toNonBeingImpossible`
fails `admitsProperty` (Τοπ. Ε.9). -/
theorem potential_property_division :
    (∀ t, (potentialProperty t).target = t) ∧
      (∀ p, potentialProperty p.target = p) ∧
      Fintype.card PotentialProperty = 3 ∧
      (∀ p : PotentialProperty, p.admitsProperty = false ↔ p = .toNonBeingImpossible) := by
  decide

/-- Whether a property is stated by a superlative (Τοπ. Ε.9). -/
inductive SuperlativeMode where
  | bySuperlative
  | withoutSuperlative
  deriving DecidableEq, Fintype

/-- Superlative vs non-superlative property cases in Τοπ. Ε.9 order. -/
inductive SuperlativeProperty where
  | bySuperlative
  | notBySuperlative
  deriving DecidableEq, Fintype

def SuperlativeProperty.mode : SuperlativeProperty → SuperlativeMode
  | .bySuperlative => .bySuperlative
  | .notBySuperlative => .withoutSuperlative

/-- The Τοπ. Ε.9 division of superlative properties. -/
-- ethica:begin superlativeProperty
def superlativeProperty : SuperlativeMode → SuperlativeProperty
  | .bySuperlative => .bySuperlative
  | .withoutSuperlative => .notBySuperlative
-- ethica:end superlativeProperty

/-- Whether the superlative test admits a property: only `notBySuperlative` (Τοπ. Ε.9). -/
-- ethica:begin superlativePropertyAdmits
def SuperlativeProperty.admitsProperty : SuperlativeProperty → Bool
  | .bySuperlative => false
  | .notBySuperlative => true
-- ethica:end superlativePropertyAdmits

/-- Superlative properties biject with `SuperlativeMode`, and only `notBySuperlative` admits a
property (Τοπ. Ε.9). -/
theorem superlative_property_division :
    (∀ m, (superlativeProperty m).mode = m) ∧
      (∀ s, superlativeProperty s.mode = s) ∧
      Fintype.card SuperlativeProperty = 2 ∧
      (∀ s : SuperlativeProperty, s.admitsProperty = true ↔ s = .notBySuperlative) := by
  decide

/-- info: 'Divisions.predicable_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms predicable_division

/-- info: 'Divisions.refute_by_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refute_by_one

/-- info: 'Divisions.establish_needs_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms establish_needs_all

/-- info: 'Divisions.constitution_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constitution_division

/-- info: 'Divisions.deviation_shares_ruler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deviation_shares_ruler

/-- info: 'Divisions.deviation_serves_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deviation_serves_own

/-- info: 'Divisions.ranks_count_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ranks_count_below

/-- info: 'Divisions.correct_extremes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms correct_extremes

/-- info: 'Divisions.deviation_extremes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deviation_extremes

/-- info: 'Divisions.ranking_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ranking_reversal

/-- info: 'Divisions.sovereigns_enumerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sovereigns_enumerate

/-- info: 'Divisions.by_number_from_iii7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms by_number_from_iii7

/-- info: 'Divisions.by_wealth_ignores_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms by_wealth_ignores_number

/-- info: 'Divisions.iii8_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iii8_agree_iff

/-- info: 'Divisions.number_is_accident' depends on axioms: [propext] -/
#guard_msgs in
#print axioms number_is_accident

/-- info: 'Divisions.number_definition_refuted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms number_definition_refuted

/-- info: 'Divisions.number_not_in_definition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms number_not_in_definition

/-- info: 'Divisions.friendship_democracy_follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friendship_democracy_follows

/-- info: 'Divisions.friendship_left_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friendship_left_open

/-- info: 'Divisions.rhetoric_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rhetoric_division

/-- info: 'Divisions.time_of_hearer' does not depend on any axioms -/
#guard_msgs in
#print axioms time_of_hearer

/-- info: 'Divisions.end_of_hearer' does not depend on any axioms -/
#guard_msgs in
#print axioms end_of_hearer

/-- info: 'Divisions.time_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_injective

/-- info: 'Divisions.end_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms end_injective

/-- info: 'Divisions.accident_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accident_common

/-- info: 'Divisions.argue_from_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms argue_from_iff

/-- info: 'Divisions.requirement_extremes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms requirement_extremes

/-- info: 'Divisions.two_ways_but_accident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_ways_but_accident

/-- info: 'Divisions.requirements_in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms requirements_in_order

/-- info: 'Divisions.requirements_from_differentiae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms requirements_from_differentiae

/-- info: 'Divisions.universal_refuted_by_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms universal_refuted_by_one

/-- info: 'Divisions.universal_established_needs_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms universal_established_needs_all

/-- info: 'Divisions.particular_established_by_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms particular_established_by_one

/-- info: 'Divisions.particular_refuted_needs_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms particular_refuted_needs_all

/-- info: 'Divisions.established_iff_not_refuted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms established_iff_not_refuted

/-- info: 'Divisions.belongs_over_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms belongs_over_cases

/-- info: 'Divisions.refuting_establishes_the_denial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms refuting_establishes_the_denial

/-- info: 'Divisions.extreme_opposite_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extreme_opposite_involution

/-- info: 'Divisions.disposition_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disposition_division

/-- info: 'Divisions.table_cardinalities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms table_cardinalities

/-- info: 'Divisions.unnamed_states_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unnamed_states_exact

/-- info: 'Divisions.unnamed_excess_only_courage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unnamed_excess_only_courage

/-- info: 'Divisions.model_supplied_only_friendliness_extremes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms model_supplied_only_friendliness_extremes

/-- info: 'Divisions.naming_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms naming_counts

/-- info: 'Divisions.aristotelian_name_strictly_stronger_than_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aristotelian_name_strictly_stronger_than_label

/-- info: 'Divisions.more_opposed_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms more_opposed_structure

/-- info: 'Divisions.named_catalogue_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms named_catalogue_exact

/-- info: 'Divisions.dyad_and_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dyad_and_means

/-- info: 'Divisions.voluntary_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms voluntary_division

/-- info: 'Divisions.voluntary_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms voluntary_trichotomy

/-- info: 'Divisions.mixed_separates_unqualified_from_at_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mixed_separates_unqualified_from_at_time

/-- info: 'Divisions.regret_splits_ignorance' does not depend on any axioms -/
#guard_msgs in
#print axioms regret_splits_ignorance

/-- info: 'Divisions.force_unique_external_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms force_unique_external_origin

/-- info: 'Divisions.harm_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms harm_division

/-- info: 'Divisions.unjust_agent_implies_unjust_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unjust_agent_implies_unjust_act

/-- info: 'Divisions.harm_voluntariness_and_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms harm_voluntariness_and_choice

/-- info: 'Divisions.voluntary_harm_force_and_acrasia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms voluntary_harm_force_and_acrasia

/-- info: 'Divisions.friendship_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friendship_division

/-- info: 'Divisions.useful_only_instrument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms useful_only_instrument

/-- info: 'Divisions.perfect_unique_per_se_and_enduring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms perfect_unique_per_se_and_enduring

/-- info: 'Divisions.perfect_subsumes_all_lovables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms perfect_subsumes_all_lovables

/-- info: 'Divisions.relation_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relation_division

/-- info: 'Divisions.friendship_requires_all_three_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friendship_requires_all_three_conditions

/-- info: 'Divisions.intellectual_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intellectual_division

/-- info: 'Divisions.rational_parts_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rational_parts_partition

/-- info: 'Divisions.wisdom_unites_comprehension_and_science' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wisdom_unites_comprehension_and_science

/-- info: 'Divisions.each_rational_part_has_unique_virtue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms each_rational_part_has_unique_virtue

/-- info: 'Divisions.particular_justice_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms particular_justice_division

/-- info: 'Divisions.justice_proportion_and_worth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms justice_proportion_and_worth

/-- info: 'Divisions.transaction_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transaction_division

/-- info: 'Divisions.involuntary_transactions_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms involuntary_transactions_partition

/-- info: 'Divisions.geometric_alternando_and_whole' depends on axioms: [propext] -/
#guard_msgs in
#print axioms geometric_alternando_and_whole

/-- info: 'Divisions.arithmetic_restoration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms arithmetic_restoration

/-- info: 'Divisions.household_friendship_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms household_friendship_division

/-- info: 'Divisions.household_equality_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms household_equality_partition

/-- info: 'Divisions.household_likeness_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms household_likeness_counts

/-- info: 'Divisions.household_rightness_differs_only_for_despotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms household_rightness_differs_only_for_despotic

/-- info: 'Divisions.household_friendship_embed_and_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms household_friendship_embed_and_section

/-- info: 'Divisions.avoidable_character_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms avoidable_character_division

/-- info: 'Divisions.self_control_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms self_control_division

/-- info: 'Divisions.self_control_signatures_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms self_control_signatures_distinct

/-- info: 'Divisions.endurance_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endurance_division

/-- info: 'Divisions.endurance_opposite_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endurance_opposite_involution

/-- info: 'Divisions.acrasia_species_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms acrasia_species_division

/-- info: 'Divisions.acrasia_impetuosity_better' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms acrasia_impetuosity_better

/-- info: 'Divisions.soul_part_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms soul_part_division

/-- info: 'Divisions.virtue_genus_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms virtue_genus_division

/-- info: 'Divisions.end_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms end_kind_division

/-- info: 'Divisions.end_kind_completeness_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms end_kind_completeness_order

/-- info: 'Divisions.good_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_kind_division

/-- info: 'Divisions.life_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms life_kind_division

/-- info: 'Divisions.activity_motion_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms activity_motion_division

/-- info: 'Divisions.happiness_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms happiness_kind_division

/-- info: 'Divisions.happiness_uses_part_unique_virtue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms happiness_uses_part_unique_virtue

/-- info: 'Divisions.contemplation_sharer_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contemplation_sharer_division

/-- info: 'Divisions.soul_occurrence_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms soul_occurrence_division

/-- info: 'Divisions.mean_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mean_kind_division

/-- info: 'Divisions.mean_receptivity_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mean_receptivity_division

/-- info: 'Divisions.political_justice_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms political_justice_division

/-- info: 'Divisions.just_deed_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms just_deed_division

/-- info: 'Divisions.law_measure_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms law_measure_division

/-- info: 'Divisions.phronesis_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phronesis_kind_division

/-- info: 'Divisions.practical_faculty_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms practical_faculty_division

/-- info: 'Divisions.utility_friendship_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms utility_friendship_division

/-- info: 'Divisions.agreement_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms agreement_kind_division

/-- info: 'Divisions.desire_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms desire_kind_division

/-- info: 'Divisions.choice_or_opinion_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choice_or_opinion_division

/-- info: 'Divisions.deliberation_object_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deliberation_object_division

/-- info: 'Divisions.courage_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms courage_mode_division

/-- info: 'Divisions.citizen_courage_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms citizen_courage_division

/-- info: 'Divisions.acrasia_qualification_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms acrasia_qualification_division

/-- info: 'Divisions.pleasure_genus_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleasure_genus_division

/-- info: 'Divisions.self_love_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms self_love_kind_division

/-- info: 'Divisions.natural_pleasure_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms natural_pleasure_division

/-- info: 'Divisions.acrasia_rank_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms acrasia_rank_division

/-- info: 'Divisions.spirit_or_appetite_acrasia_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spirit_or_appetite_acrasia_division

/-- info: 'Divisions.craft_or_virtue_criterion_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms craft_or_virtue_criterion_division

/-- info: 'Divisions.virtue_condition_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms virtue_condition_division

/-- info: 'Divisions.goodness_origin_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goodness_origin_division

/-- info: 'Divisions.command_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms command_kind_division

/-- info: 'Divisions.opinative_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opinative_kind_division

/-- info: 'Divisions.ethical_virtue_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ethical_virtue_kind_division

/-- info: 'Divisions.justice_scope_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms justice_scope_division

/-- info: 'Divisions.community_justice_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms community_justice_division

/-- info: 'Divisions.pleasure_relation_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleasure_relation_division

/-- info: 'Divisions.pleasure_quality_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleasure_quality_division

/-- info: 'Divisions.honour_rank_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honour_rank_division

/-- info: 'Divisions.pleasure_seat_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleasure_seat_division

/-- info: 'Divisions.sense_pleasure_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sense_pleasure_division

/-- info: 'Divisions.appetite_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms appetite_kind_division

/-- info: 'Divisions.wealth_action_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wealth_action_division

/-- info: 'Divisions.wealth_vice_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wealth_vice_division

/-- info: 'Divisions.illiberality_part_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms illiberality_part_division

/-- info: 'Divisions.shame_age_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shame_age_division

/-- info: 'Divisions.shame_or_virtue_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shame_or_virtue_division

/-- info: 'Divisions.irascible_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms irascible_kind_division

/-- info: 'Divisions.boaster_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boaster_kind_division

/-- info: 'Divisions.ironist_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ironist_kind_division

/-- info: 'Divisions.friendship_deception_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friendship_deception_division

/-- info: 'Divisions.friendship_dissolution_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friendship_dissolution_division

/-- info: 'Divisions.goodwill_rank_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goodwill_rank_division

/-- info: 'Divisions.reciprocity_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reciprocity_kind_division

/-- info: 'Divisions.unjust_suffering_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unjust_suffering_division

/-- info: 'Divisions.distribution_party_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms distribution_party_division

/-- info: 'Divisions.justice_subject_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms justice_subject_division

/-- info: 'Divisions.wealth_virtue_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wealth_virtue_division

/-- info: 'Divisions.possession_or_work_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms possession_or_work_division

/-- info: 'Divisions.worth_estimation_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms worth_estimation_division

/-- info: 'Divisions.magnanimity_vice_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms magnanimity_vice_division

/-- info: 'Divisions.social_or_friendship_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms social_or_friendship_division

/-- info: 'Divisions.excess_pleaser_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms excess_pleaser_kind_division

/-- info: 'Divisions.comedy_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms comedy_kind_division

/-- info: 'Divisions.social_mean_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms social_mean_division

/-- info: 'Divisions.equality_order_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms equality_order_division

/-- info: 'Divisions.loving_side_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loving_side_division

/-- info: 'Divisions.community_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms community_kind_division

/-- info: 'Divisions.benefaction_party_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms benefaction_party_division

/-- info: 'Divisions.happiness_source_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms happiness_source_division

/-- info: 'Divisions.fortune_event_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fortune_event_division

/-- info: 'Divisions.community_friendship_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms community_friendship_division

/-- info: 'Divisions.kinship_relation_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kinship_relation_division

/-- info: 'Divisions.repayment_measure_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repayment_measure_division

/-- info: 'Divisions.debt_ruling_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms debt_ruling_division

/-- info: 'Divisions.friend_number_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friend_number_division

/-- info: 'Divisions.friend_need_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friend_need_division

/-- info: 'Divisions.good_fortune_presence_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_fortune_presence_division

/-- info: 'Divisions.fearful_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fearful_kind_division

/-- info: 'Divisions.fearful_scale_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fearful_scale_division

/-- info: 'Divisions.fear_state_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fear_state_division

/-- info: 'Divisions.pleasure_opinion_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleasure_opinion_division

/-- info: 'Divisions.opposition_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opposition_mode_division

/-- info: 'Divisions.activity_choice_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms activity_choice_division

/-- info: 'Divisions.per_se_activity_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms per_se_activity_division

/-- info: 'Divisions.end_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms end_mode_division

/-- info: 'Divisions.science_rank_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms science_rank_division

/-- info: 'Divisions.known_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms known_kind_division

/-- info: 'Divisions.good_sense_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_sense_division

/-- info: 'Divisions.choice_object_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choice_object_division

/-- info: 'Divisions.wish_object_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wish_object_division

/-- info: 'Divisions.intemperance_or_cowardice_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intemperance_or_cowardice_division

/-- info: 'Divisions.euboulia_contrast_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms euboulia_contrast_division

/-- info: 'Divisions.euboulia_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms euboulia_kind_division

/-- info: 'Divisions.knowledge_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms knowledge_mode_division

/-- info: 'Divisions.pleasure_objection_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleasure_objection_division

/-- info: 'Divisions.suffering_or_doing_injustice_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms suffering_or_doing_injustice_division

/-- info: 'Divisions.unequal_friendship_party_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unequal_friendship_party_division

/-- info: 'Divisions.living_together_friendship_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms living_together_friendship_division

/-- info: 'Divisions.action_or_state_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms action_or_state_division

/-- info: 'Divisions.courage_sphere_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms courage_sphere_division

/-- info: 'Divisions.courage_aspect_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms courage_aspect_division

/-- info: 'Divisions.honour_virtue_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honour_virtue_division

/-- info: 'Divisions.self_relation_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms self_relation_division

/-- info: 'Divisions.blessed_friend_need_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blessed_friend_need_division

/-- info: 'Divisions.living_together_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms living_together_mode_division

/-- info: 'Divisions.polis_bond_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms polis_bond_division

/-- info: 'Divisions.friendship_sense_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friendship_sense_division

/-- info: 'Divisions.friendship_activity_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friendship_activity_division

/-- info: 'Divisions.fondness_or_friendship_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fondness_or_friendship_division

/-- info: 'Divisions.lesser_friendship_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lesser_friendship_division

/-- info: 'Divisions.good_scope_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_scope_division

/-- info: 'Divisions.politics_listener_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms politics_listener_division

/-- info: 'Divisions.friends_fortune_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friends_fortune_division

/-- info: 'Divisions.activity_measure_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms activity_measure_division

/-- info: 'Divisions.extreme_rank_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extreme_rank_division

/-- info: 'Divisions.mean_account_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mean_account_division

/-- info: 'Divisions.acrasia_aporia_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms acrasia_aporia_division

/-- info: 'Divisions.acratic_or_wicked_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms acratic_or_wicked_division

/-- info: 'Divisions.acrasia_origin_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms acrasia_origin_division

/-- info: 'Divisions.seeming_bad_pleasure_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seeming_bad_pleasure_division

/-- info: 'Divisions.pleasure_state_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleasure_state_division

/-- info: 'Divisions.pain_badness_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pain_badness_division

/-- info: 'Divisions.happiness_or_good_fortune_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms happiness_or_good_fortune_division

/-- info: 'Divisions.pleasure_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleasure_mode_division

/-- info: 'Divisions.pleased_nature_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pleased_nature_division

/-- info: 'Divisions.syllogism_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms syllogism_kind_division

/-- info: 'Divisions.dialectic_use_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dialectic_use_division

/-- info: 'Divisions.sameness_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sameness_kind_division

/-- info: 'Divisions.numerical_sameness_rendering_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms numerical_sameness_rendering_division

/-- info: 'Divisions.category_genus_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms category_genus_catalogue

/-- info: 'Divisions.category_signification_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms category_signification_division

/-- info: 'Divisions.problem_aim_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms problem_aim_division

/-- info: 'Divisions.thesis_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thesis_kind_division

/-- info: 'Divisions.dialectical_argument_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dialectical_argument_kind_division

/-- info: 'Divisions.dialectic_tool_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dialectic_tool_division

/-- info: 'Divisions.proposition_part_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition_part_division

/-- info: 'Divisions.treatment_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms treatment_mode_division

/-- info: 'Divisions.difference_inquiry_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms difference_inquiry_division

/-- info: 'Divisions.likeness_inquiry_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms likeness_inquiry_division

/-- info: 'Divisions.faculty_end_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms faculty_end_division

/-- info: 'Divisions.method_order_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms method_order_division

/-- info: 'Divisions.non_dialectical_item_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms non_dialectical_item_division

/-- info: 'Divisions.dialectical_proposition_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dialectical_proposition_kind_division

/-- info: 'Divisions.name_community_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms name_community_division

/-- info: 'Divisions.contrary_disagreement_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contrary_disagreement_division

/-- info: 'Divisions.same_name_genera_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_name_genera_division

/-- info: 'Divisions.extra_premise_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extra_premise_kind_division

/-- info: 'Divisions.syllogism_course_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms syllogism_course_division

/-- info: 'Divisions.hard_problem_cause_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hard_problem_cause_division

/-- info: 'Divisions.dialogue_task_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dialogue_task_division

/-- info: 'Divisions.meeting_aim_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meeting_aim_division

/-- info: 'Divisions.thesis_standing_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thesis_standing_division

/-- info: 'Divisions.answer_rule_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms answer_rule_division

/-- info: 'Divisions.ambiguity_response_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambiguity_response_division

/-- info: 'Divisions.syllogistic_premise_role_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms syllogistic_premise_role_division

/-- info: 'Divisions.disreputable_hypothesis_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disreputable_hypothesis_division

/-- info: 'Divisions.objection_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms objection_kind_division

/-- info: 'Divisions.argument_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms argument_kind_division

/-- info: 'Divisions.false_argument_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms false_argument_mode_division

/-- info: 'Divisions.begging_question_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms begging_question_mode_division

/-- info: 'Divisions.begging_error_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms begging_error_division

/-- info: 'Divisions.dialectic_task_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dialectic_task_division

/-- info: 'Divisions.greatest_consequence_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms greatest_consequence_division

/-- info: 'Divisions.sameness_divergence_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sameness_divergence_division

/-- info: 'Divisions.sameness_topos_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sameness_topos_division

/-- info: 'Divisions.contrary_definition_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contrary_definition_division

/-- info: 'Divisions.definition_comparison_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms definition_comparison_division

/-- info: 'Divisions.ready_topos_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ready_topos_kind_division

/-- info: 'Divisions.accident_problem_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accident_problem_division

/-- info: 'Divisions.refutation_ways_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refutation_ways_division

/-- info: 'Divisions.science_choiceworthy_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms science_choiceworthy_division

/-- info: 'Divisions.good_cause_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_cause_division

/-- info: 'Divisions.consequence_inquiry_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms consequence_inquiry_division

/-- info: 'Divisions.superfluity_or_necessity_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms superfluity_or_necessity_division

/-- info: 'Divisions.choice_source_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choice_source_division

/-- info: 'Divisions.choiceworthy_proof_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choiceworthy_proof_division

/-- info: 'Divisions.degree_criterion_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms degree_criterion_division

/-- info: 'Divisions.particular_comparison_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms particular_comparison_division

/-- info: 'Divisions.particular_thesis_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms particular_thesis_division

/-- info: 'Divisions.genus_extension_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms genus_extension_division

/-- info: 'Divisions.genus_participant_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms genus_participant_division

/-- info: 'Divisions.two_genera_relation_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_genera_relation_division

/-- info: 'Divisions.genus_establishment_condition_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms genus_establishment_condition_division

/-- info: 'Divisions.taxonomic_misplacement_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms taxonomic_misplacement_division

/-- info: 'Divisions.genus_predication_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms genus_predication_mode_division

/-- info: 'Divisions.intermediate_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intermediate_mode_division

/-- info: 'Divisions.contrary_genus_establishment_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contrary_genus_establishment_division

/-- info: 'Divisions.privation_genus_topos_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms privation_genus_topos_division

/-- info: 'Divisions.relative_inherence_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relative_inherence_mode_division

/-- info: 'Divisions.state_activity_confusion_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms state_activity_confusion_division

/-- info: 'Divisions.capacity_choiceworthiness_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capacity_choiceworthiness_division

/-- info: 'Divisions.subject_predication_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms subject_predication_division

/-- info: 'Divisions.genus_more_and_less_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms genus_more_and_less_division

/-- info: 'Divisions.genus_differentia_criterion_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms genus_differentia_criterion_division

/-- info: 'Divisions.property_kind_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms property_kind_division

/-- info: 'Divisions.relative_property_problem_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relative_property_problem_division

/-- info: 'Divisions.not_more_known_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_more_known_mode_division

/-- info: 'Divisions.repetition_mode_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repetition_mode_division

/-- info: 'Divisions.self_use_property_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms self_use_property_division

/-- info: 'Divisions.perceptible_property_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms perceptible_property_division

/-- info: 'Divisions.property_subject_order_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms property_subject_order_division

/-- info: 'Divisions.property_temporal_order_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms property_temporal_order_division

/-- info: 'Divisions.property_qualification_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms property_qualification_catalogue

/-- info: 'Divisions.homoeomerous_property_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms homoeomerous_property_division

/-- info: 'Divisions.affirmation_negation_topos_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affirmation_negation_topos_division

/-- info: 'Divisions.similarly_or_alike_related_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms similarly_or_alike_related_division

/-- info: 'Divisions.being_becoming_perishing_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms being_becoming_perishing_division

/-- info: 'Divisions.more_and_less_property_topos_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms more_and_less_property_topos_division

/-- info: 'Divisions.similarly_belonging_topos_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms similarly_belonging_topos_division

/-- info: 'Divisions.similarly_related_vs_belonging_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms similarly_related_vs_belonging_division

/-- info: 'Divisions.potential_property_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potential_property_division

/-- info: 'Divisions.superlative_property_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms superlative_property_division

end Divisions
