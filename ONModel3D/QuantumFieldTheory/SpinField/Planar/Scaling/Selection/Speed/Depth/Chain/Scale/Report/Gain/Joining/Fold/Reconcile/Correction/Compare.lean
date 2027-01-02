module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same order and coefficient tolerance suffice for every pair of endpoint labels, at both the full length and length zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

open Filter Finset Network PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Meet.Graph (Entries)
open Reconcile.Projection (words rawGram inverse changePrice)
open scoped Classical Matrix _root_.Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {u : Wide}
    {l i k : ℕ} {K P E H δ : ℝ} {θ : X → ℤ → Table.Map F.Tone} {x : X}
    {Z : Matrix κ κ Direction}

open Meet (depth)

def Valid (A Z : Matrix κ κ Direction) : Prop :=
  A*Z = 1 ∧ Entries realNorm (Z.map (coeff 0)) 5

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem valid_of_inverse [dκ : DecidableEq κ] {A : Matrix κ κ Direction}
    (hz : A*Z = 1) (h : ∀ a c, |coeff 0 (Z a c)| ≤ 5) : Valid A Z := by
  have he : dκ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [he] at hz
  refine ⟨hz,fun a c => ?_⟩
  rw [Matrix.map_apply,realNorm_eq]
  exact h a c

set_option maxHeartbeats 1100000 in
theorem Regular.compare (hr : Regular B u l k θ x K P) (hp : F.Paid N F.bound)
    (Y : ℕ → Fin F.ends.count → Fin F.ends.count → Direction)
    {w : ℕ → ℝ} {b s : ℕ} (hl : l < 2*depth w b s)
    (hZ : Valid (weighted F.ends (Y 0)) Z)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hδ : 0 ≤ δ) (he : fee F w b k s * δ ≤ 1)
    (hh : ∀ n, n = 0 ∨ n = l+1 → ∀ a c, ∀ q ≤ k,
      |coeff q (Y n a c) - coeff q (words o u l θ x (F.bridge a c n))| ≤ δ)
    (hi : i ≤ k) (a c : κ) :
    |coeff i ((((F.ratio.val^3)^(l+1) : ℝ) • weighted F.ends (Y (l+1)) * Z) a c) -
      jetValue (timed B u l a c ∘ θ) i x| ≤
      changePrice κ k (K+5) (P+1) * (fee F w b k s * δ) := by
  have hB : 1 ≤ F.ratio.val^3 := one_le_pow₀ F.ratio_ge
  have hv (n : ℕ) (hn : n = 0 ∨ n = l+1) :
      Entries (testNorm k 1)
        ((F.ratio.val^3)^n • weighted F.ends (Y n) - Projection.scaled F (words o u l θ x) n)
        (fee F w b k s * δ) := by
    rw [fee,mul_assoc,mul_assoc]
    exact scaled hδ (pow_le_pow_right₀ hB (by omega)) (hh n hn)
  have hg := hv 0 (Or.inl rfl)
  rw [pow_zero,one_smul] at hg
  exact hr.series hp hZ.1 hZ.2 (hv _ (Or.inr rfl)) hg hK hP he hi a c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
