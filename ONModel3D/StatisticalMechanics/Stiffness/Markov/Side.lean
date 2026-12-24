module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Plane
public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit

/-! In a homogeneous phase of maximal magnetization, the mean of a reading of
one closed side of a lattice plane given the whole other closed side is its
mean given the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory CenterPlane
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The lattice plane `x i = c` and its two closed sides. -/
def level (i : Fin 3) (c : ℤ) : Set Site := {x | x i = c}

def lower (i : Fin 3) (c : ℤ) : Set Site := {x | x i ≤ c}

def upper (i : Fin 3) (c : ℤ) : Set Site := {x | c ≤ x i}

theorem level_subset_upper (i : Fin 3) (c : ℤ) : level i c ⊆ upper i c := fun _ h => ge_of_eq h

/-- The mean of `F` given the spins of `U`. -/
def given (ν : ProbabilityMeasure (SpinConfiguration N)) (U : Set Site)
    (F : SpinConfiguration N → ℝ) : SpinConfiguration N → ℝ := ν.toMeasure[F | observed N U]

theorem determined (hβ : 0 < β) (h : IsPhase β ν) : Determined β ν :=
  ⟨h.stationary,h.gibbs,
    (PhaseDiagram.maximal_phase hβ h.stationary h.gibbs h.length).2⟩

/-- The mirror of the sites at the plane `x i = c`. -/
def mirror (i : Fin 3) (c : ℤ) : Equiv.Perm Site :=
  Function.Involutive.toPerm (axisReflection i (2*c)) fun x => by simp [axisReflection]

theorem mirror_apply (i : Fin 3) (c : ℤ) (x : Site) : mirror i c x i = 2*c - x i :=
  Function.update_self ..

theorem mirror_symm (i : Fin 3) (c : ℤ) : (mirror i c).symm = mirror i c :=
  Function.Involutive.toPerm_symm _

theorem mirror_level {i : Fin 3} {c : ℤ} {x : Site} (hx : x ∈ level i c) : mirror i c x = x := by
  have h : x i = c := hx
  change Function.update x i (2*c - x i) = x
  rw [h,show 2*c - c = x i by omega,Function.update_eq_self]

theorem mirror_preserving (hβ : 0 < β) (h : IsPhase β ν) (i : Fin 3) (c : ℤ) :
    MeasurePreserving (reindex (N := N) (mirror i c)) ν.toMeasure ν.toMeasure :=
  QuantumFieldTheory.SpinField.Critical.HasCubicSymmetry.axis
    (QuantumFieldTheory.SpinField.OrderedPhase.reflectionPositive_of_maximal hβ h.stationary
      h.gibbs h.length).cubic h.stationary i (2*c)

private theorem move_level (hβ : 0 < β) (h : IsPhase β ν) (i : Fin 3) (c : ℤ)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) :
    (StronglyMeasurable[observed N (lower i c)] F →
      given ν (upper i c) F =ᵐ[ν.toMeasure] given ν (level i c) F) ∧
    (StronglyMeasurable[observed N (upper i c)] F →
      given ν (lower i c) F =ᵐ[ν.toMeasure] given ν (level i c) F) := by
  let e : Equiv.Perm Site := Equiv.addLeft (Pi.single i c : Site)
  have he (x : Site) : e x i = c + x i := by simp [e]
  have hp : MeasurePreserving (reindex (N := N) e) ν.toMeasure ν.toMeasure := h.stationary _
  have hp' : MeasurePreserving (reindex (N := N) e.symm) ν.toMeasure ν.toMeasure := by
    have hs : (e.symm : Site → Site) = fun x => -(Pi.single i c : Site) + x := by
      funext x
      rfl
    convert h.stationary (-(Pi.single i c : Site)) using 1
    funext σ x
    exact congrArg σ (congrFun hs x)
  let G (σ : SpinConfiguration N) := F (reindex e.symm σ)
  have hG : Integrable G ν.toMeasure := hp'.integrable_comp_of_integrable hF
  have hGF : (fun σ => G (reindex e σ)) = F := funext fun σ => congrArg F
    (funext fun x => congrArg σ (e.apply_symm_apply x))
  have ht {U V : Set Site} (hUV : ∀ x, e x ∈ V ↔ x ∈ U) :
      given ν V F =ᵐ[ν.toMeasure] fun σ => given ν U G (reindex e σ) := by
    have hh := condExp_reindex e hp hUV hG
    rwa [hGF] at hh
  have hu (x : Site) : e x ∈ upper i c ↔ x ∈ {y : Site | 0 ≤ y i} := by
    simp only [upper,Set.mem_ofPred_eq,he]; omega
  have hl (x : Site) : e x ∈ lower i c ↔ x ∈ {y : Site | y i ≤ 0} := by
    simp only [lower,Set.mem_ofPred_eq,he]; omega
  have hq (x : Site) : e x ∈ level i c ↔ x ∈ plane i := by
    simp only [level,plane,Set.mem_ofPred_eq,he]; omega
  have hm {U V : Set Site} (hUV : ∀ x, e x ∈ V ↔ x ∈ U)
      (hV : StronglyMeasurable[observed N V] F) : StronglyMeasurable[observed N U] G :=
    hV.comp_measurable (measurable_reindex (e := e.symm) fun x => by
      rw [← hUV,e.apply_symm_apply])
  have hd := determined hβ h
  constructor
  · intro hF'
    have hc : (fun σ => given ν {y : Site | 0 ≤ y i} G (reindex e σ)) =ᵐ[ν.toMeasure]
        fun σ => given ν (plane i) G (reindex e σ) :=
      hp.quasiMeasurePreserving.ae (condExp_upper_zero hd hG (hm hl hF'))
    exact (ht hu).trans (hc.trans (ht hq).symm)
  · intro hF'
    have hc : (fun σ => given ν {y : Site | y i ≤ 0} G (reindex e σ)) =ᵐ[ν.toMeasure]
        fun σ => given ν (plane i) G (reindex e σ) :=
      hp.quasiMeasurePreserving.ae (condExp_lower_zero hd hG (hm hu hF'))
    exact (ht hl).trans (hc.trans (ht hq).symm)

theorem given_upper (hβ : 0 < β) (h : IsPhase β ν) (i : Fin 3) (c : ℤ)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure)
    (hm : StronglyMeasurable[observed N (lower i c)] F) :
    given ν (upper i c) F =ᵐ[ν.toMeasure] given ν (level i c) F := (move_level hβ h i c hF).1 hm

theorem given_lower (hβ : 0 < β) (h : IsPhase β ν) (i : Fin 3) (c : ℤ)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure)
    (hm : StronglyMeasurable[observed N (upper i c)] F) :
    given ν (lower i c) F =ᵐ[ν.toMeasure] given ν (level i c) F := (move_level hβ h i c hF).2 hm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
