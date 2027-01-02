module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Invoice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Positive

/-! Record estimates on every admissible list. A pointwise score cap also bounds each subproduct and removes the overflow term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Critical Filter Finset Real TreeJet WordJet Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g j s k : ℕ} {K : Channel (width m) A}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {N : ℕ → ℕ} {w : List Signal.Mark}
    {B H c δ α : ℝ}

local notation "Y" => Entry.thin m g j
local notation "T" => Survey.panel K Y mark w
local notation "p" => mean (q s (-(j:ℤ))) (Survey.sites K Y w)

def Scored (K : Channel (width m) A) (g j : ℕ) (w : List Signal.Mark)
    (mark : Fin 2 → A → ℝ) (z : Letters A) (B : ℝ) : Prop :=
  let T₀ := Survey.panel K (Entry.thin m g j) mark w
  let p₀ := mean z T₀.sites
  T₀.Positive p₀ ∧ ∀ o ∈ T₀.atoms, ∀ i ∈ T₀.legs, |T₀.score p₀ o i| ≤ B

variable {z : Letters A} (h : Scored K g j w mark z B)

include h in
theorem Scored.subword :
    let p₀ := mean z (T).sites
    Subword (T).atoms (fun o => p₀ ((T).joint o)) (T).legs ((T).score p₀) B := by
  intro p₀ E hE
  have he : ∑ o ∈ (T).atoms, p₀ ((T).joint o) = 1 := Survey.complete_sum K Y w z
  calc
    _ ≤ ∑ o ∈ (T).atoms, p₀ ((T).joint o) * (B^E.card)^2 := by
      refine sum_le_sum fun o ho => mul_le_mul_of_nonneg_left ?_ (h.1.joint o ho).le
      apply sq_le_sq.mpr
      rw [abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => h.2 o ho i (hE hi))).trans
        (by rw [prod_const]; exact le_abs_self _)
    _ = _ := by rw [← sum_mul,he,one_mul]

omit [MeasurableSingletonClass A] in
include h in
theorem Scored.overflow (c : ℝ) :
    let p₀ := mean z (T).sites
    ∀ i ∈ (T).legs,
      (∑ o ∈ (T).atoms, p₀ ((T).joint o) * (if B < |(T).score p₀ o i| then 1 else 0)) ≤
        exp (-c*j) := by
  intro p₀ i hi
  rw [sum_eq_zero (fun o ho => ?_)]
  · exact (exp_pos _).le
  rw [ite_eq_right (not_lt.mpr (h.2 o ho i hi)),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
