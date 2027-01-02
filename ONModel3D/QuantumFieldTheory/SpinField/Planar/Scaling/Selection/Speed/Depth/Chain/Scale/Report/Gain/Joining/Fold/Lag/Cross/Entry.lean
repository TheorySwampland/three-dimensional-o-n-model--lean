module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Average

/-! Recover one actual weighted template at the parent time by averaging all children. The factor multiplying the parent covariance uses precisely its own reference degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent late_high late_stage)
open Relay
open Actual.Ancestor.Insert (pair)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {W : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction}
    {u : List Signal.Mark} {ζ : ℝ} {o d : ℕ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable [Nonempty A] {P : ℕ}

theorem parent_entry (hQ : Meet.Mixing.Interior Q)
    (hU : ∀ s n, Baseline U s n) (hu : ∀ s n, Consistent U s n)
    (ht : Compared hQ U W k (TreeJet.Layout.budget m N) s j (exp (-(P:ℝ)*j)))
    (hq : Budget F b ζ lab U K k P s j) (ha : ∀ i a, |lab i a| ≤ 1)
    (hj : 1 ≤ j) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hd : Band.Live F K j d) (hB : F.ratio.val = B)
    (H : ∀ c : ↥(box m), Layout.Context Q N j B n c.val R ρ F b ε r)
    (hi : i ≤ n) (hp : ∀ c : ↥(box m), ‖c.val‖ ≤ width m)
    (hr : Layout.level F.ratio r i = Axis.scale F d j) (hF : F.period = width m)
    (z : κ) (w : (b.outer z).support) (ho : o ≤ k) :
    let v := Axis.scale F d (j-1)
    let u := Raw.code b.unit v w.val.val
    let T₀ := table (hU s (-(j:ℤ))) (Layout.domain m j) x
    let a := Lag.Panel.scaled ζ lab
    |(∑ c : ↥(box m), coeff o (C (Relay.volume B r.val i) * T₀.law
        (Compare.coarse (H c) hi z w (hp c) a U s x * Record.original (H c) T₀ (W s j x y)))) -
      Fintype.card (↥(box m)) * coeff o (C (v.val^3) *
        insertMarked a U s (j-1) u (W s (j-1)) x y)| ≤
      Fintype.card (↥(box m)) * exp (-2*j) := by
  intro v u T₀ a
  obtain ⟨he,hv⟩ := previous_scale hj hF hr
  let c₀ : ↥(box m) := ⟨0,mem_box_norm.mpr (by rw [norm_zero]; exact Nat.cast_nonneg _)⟩
  obtain ⟨hn,hsize⟩ := Raw.bounded_size (H c₀) (le_refl _)
  have hn' := (Nat.pow_le_pow_left (Nat.sub_le j 1) 2).trans hn
  have hs : sites j u ⊆ box (Layout.size m j) := by
    have h := (Raw.both (H c₀) hi z w).2
    rw [he] at h
    exact h
  let g := Raw.test j u lab hs
  let A₀ := factor ζ lab U s (j-1) u x
  have hraw := ht _ hsize hn hn' g (Raw.bounded hs ha) x hx y hy
  have hget (c : ↥(box m)) :=
    parent (H c) hi (hp c) hj z w lab ζ (hU s (-(j:ℤ))) (hu _ _)
      x (W s j x y) hQ hn he hs
  have hnext := result_test (hU s (-((j-1:ℕ):ℤ))) (hu _ _) hs hn' lab ζ x y (W s (j-1))
  have hp' (c : ↥(box m)) :
      T₀.law (Compare.coarse (H c) hi z w (hp c) a U s x * Record.original (H c) T₀ (W s j x y)) =
        A₀ * source hQ U s j x (W s j x y) hn g c := hget c
  have hp'' : insertMarked a U s (j-1) u (W s (j-1)) x y =
      A₀ * target U s (j-1) x (W s (j-1) x y) hn' g := hnext
  simp_rw [hp',hp'',volume hB,hv]
  exact (cell_average hraw ho A₀ v.val).trans
    (mul_le_mul_of_nonneg_left (hq x hx d hd z w) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
