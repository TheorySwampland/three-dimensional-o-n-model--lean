module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Appell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Linked

/-! Fine and coarse endpoints of one labelled term. Singleton Wick factors at the coarse
endpoints are the ordinary fields, deficit-mirror.md, L3.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open Table.Partition Table.Partition.Series
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R f n : ℕ}

/-- The `f` fine slots and `n` coarse factors. -/
abbrev Tag (f n : ℕ) := Fin f ⊕ Fin n

/-- Each label has two ends. The front fine ends have second coordinate `true`. -/
abbrev Endpoint (f n : ℕ) := Tag f n × Bool

/-- Two groups of fine ends and one group for each single coarse end. -/
def group (z : Endpoint f n) : Bool ⊕ (Fin n × Bool) :=
  z.1.elim (fun _ => .inl z.2) fun l => .inr (l, z.2)

def fineEnd (n : ℕ) (b : Bool) : Fin f ↪ Endpoint f n :=
  ⟨fun l => (.inl l, b), fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)⟩

theorem fineEnd_apply (n : ℕ) (b : Bool) (l : Fin f) :
    fineEnd n b l = (Sum.inl l, b) := rfl

theorem fine_group (f n : ℕ) (b : Bool) :
    {z ∈ (univ : Finset (Endpoint f n)) | group z = .inl b} = (univ : Finset (Fin f)).map (fineEnd n b) := by
  ext z
  rcases z with ⟨l | l, t⟩ <;> simp [group, fineEnd_apply, eq_comm]

theorem coarse_group (f : ℕ) (l : Fin n) (b : Bool) :
    {z ∈ (univ : Finset (Endpoint f n)) | group z = .inr (l, b)} = {(.inr l, b)} := by
  ext z
  rw [mem_filter, mem_singleton]
  rcases z with ⟨l' | l', t⟩ <;> simp [group]

theorem wick_single {J : Type} [DecidableEq J] (hs : IsSpinSymmetric ν) (x : J → Site)
    (l : J) (σ : SpinConfiguration N) :
    wick (cumul (state ν.toMeasure) fun z => signalAt i j ν R (x z))
      (fun z => signalAt i j ν R (x z) σ) {l} = signalAt i j ν R (x l) σ := by
  rw [wick_eq, ← insert_empty_eq, expo_insert _ (notMem_empty _), Series.mul_empty,
    expo_empty, mul_one, slot_apply _ (notMem_empty _), insert_empty_eq, Series.sub_apply,
    cumul_apply, cumulant_single (state_one ν), signal_mean hs, sub_zero]
  simp [single]

theorem wick_mapped {J : Type} [DecidableEq J] (x : J → Site) (e : Fin f ↪ J)
    (σ : SpinConfiguration N) :
    wick (cumul (state ν.toMeasure) fun z => signalAt i j ν R (x z))
      (fun z => signalAt i j ν R (x z) σ) (univ.map e) =
      appellAt i j ν R (fun a => x (e a)) σ := by
  rw [appellAt, Tensor.appell, corrected_eq]
  refine (congrArg (fun t : Series (Fin f) ℝ => t univ) (pull_wick e _ _)).trans ?_
  exact wick_congr _ fun A _ hA => cumulant_map (state ν.toMeasure) e
    (fun z => signalAt i j ν R (x z)) hA

/-- The product of the two Wick factors and all the ordinary coarse fields. -/
def observable (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (x : Endpoint f n → Site) (σ : SpinConfiguration N) : ℝ :=
  appellAt i j ν R (fun l : Fin f => x (.inl l, true)) σ *
    appellAt i j ν R (fun l : Fin f => x (.inl l, false)) σ *
      ∏ l : Fin n, signalAt i j ν R (x (.inr l, true)) σ * signalAt i j ν R (x (.inr l, false)) σ

theorem observable_continuous (x : Endpoint f n → Site) : Continuous (observable i j ν R x) := by
  unfold observable
  exact (Continuous.mul (appell_continuous _) (appell_continuous _)).mul
    (continuous_finsetProd _ fun _ _ => (signal_continuous _ _ _ _ _).mul (signal_continuous _ _ _ _ _))

/-- The cumulant kernel, set to zero on parts wholly inside one Wick group. -/
def part (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (x : Endpoint f n → Site) : Series (Endpoint f n) ℝ :=
  cross group (cumul (state ν.toMeasure) fun z => signalAt i j ν R (x z))

theorem observable_mean (hs : IsSpinSymmetric ν) (x : Endpoint f n → Site) :
    ∫ σ, observable i j ν R x σ ∂ν.toMeasure = expo (part i j ν R x) univ := by
  rw [part, ← mean_cross (signal_linear x) (state_one ν)]
  refine congrArg (state ν.toMeasure) (funext fun σ => ?_)
  rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_prod_type]
  rw [observable, fine_group, fine_group, wick_mapped, wick_mapped]
  refine congrArg _ (prod_congr rfl fun l _ => ?_)
  rw [Fintype.prod_bool, coarse_group, coarse_group, wick_single hs, wick_single hs]

theorem observable_linked (hs : IsSpinSymmetric ν) (x : Endpoint f n → Site) :
    ∫ σ, observable i j ν R x σ ∂ν.toMeasure =
      expo (linked Prod.fst (part i j ν R x)) univ := by
  rw [observable_mean hs, ← expo_over, lift]
  simp [Mirror.over]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
