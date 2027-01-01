module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Initial

/-! Bound the mass cost and all single-leg costs simultaneously on one fixed finite support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1000000

open Critical Filter Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox thickness shell Index axis)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k n : ℕ} {K : Channel (width m) A} {w : List Signal.Mark}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {S : Finset Site}
    {mark : Fin 2 → A → ℝ} {δ M : ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w

namespace Fixed

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem weight {Ω : Type} [Fintype Ω] {Y₀ : Ω → (↥S → A) → ℝ}
    (h : Density.ChannelBound Y₀) (q : Letters A) {f : Ω → ℝ} (hm : ∀ o, f o ≤ M) :
    (∑ o, Density.mass Y₀ q o * f o) ≤ M := by
  have hn (o : Ω) : 0 ≤ Density.mass Y₀ q o :=
    sum_nonneg fun y _ => mul_nonneg MeasureTheory.measureReal_nonneg (h.nonneg o y)
  refine (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hm o) (hn o)).trans_eq ?_
  rw [← sum_mul,h.total_mass,one_mul]

variable [Nonempty A]
    (h : ∀ i S w, Meet.BoundedCoeff l (U i S w))
    (ha : ∀ s i, Baseline U s i)
variable (g j)
include h ha

theorem reserve (K : Channel (width m) A) (mark : Fin 2 → A → ℝ)
    (w : List Signal.Mark) (k n : ℕ) (hδ : 0 < δ) :
    ∃ M ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ q : Letters A,
      (∀ i : Index w, δ ≤ Real.sqrt (Profile.base
        (Profile.test U s (-(j:ℤ)) (Survey.reference K Y mark w i)))) →
      Survey.Paid K Y mark w U s (-(j:ℤ)) q x k n M := by
  let F (o : Survey.Record Y w A) (M : ℝ) (s : ℕ) :=
    ∀ x, ‖x‖ ≤ 1 → Survey.massCost K Y w U s (-(j:ℤ)) x k o ^ n ≤ M
  let G (i : Index w) (o : Survey.Output Y w A i) (M : ℝ) (s : ℕ) :=
    ∀ x, ‖x‖ ≤ 1 →
      δ ≤ Real.sqrt (Profile.base (Profile.test U s (-(j:ℤ)) (Survey.reference K Y mark w i))) →
      Survey.legCost K Y mark w U s (-(j:ℤ)) x k i o ^ n ≤ M
  obtain ⟨M,hM,hm⟩ := aggregate (l := l) univ F
    (fun _ _ _ _ hab hf x hx => (hf x hx).trans hab)
    (fun o _ => mass_at g j h ha K w k n o)
  obtain ⟨N,_,hn⟩ := aggregate (l := l) univ
    (fun i M s => ∀ o ∈ univ, G i o M s)
    (fun _ _ _ _ hab hf o ho x hx he => (hf o ho x hx he).trans hab)
    (fun i _ => aggregate univ (G i)
      (fun _ _ _ _ hab hf x hx he => (hf x hx he).trans hab)
      (fun o _ => leg_at g j h ha K mark w k n hδ i o))
  refine ⟨max M N,hM.trans (le_max_left ..),?_⟩
  filter_upwards [hm,hn] with s hm hn x hx q he
  exact ⟨weight (Survey.channel K Y w) q fun o =>
    (hm o (mem_univ _) x hx).trans (le_max_left ..),
    fun i => weight (Survey.single_channel K Y w i) q fun o =>
      (hn i (mem_univ _) o (mem_univ _) x hx (he i)).trans (le_max_right ..)⟩

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
