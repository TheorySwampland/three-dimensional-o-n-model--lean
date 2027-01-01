module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Let the real template errors multiply the transmitted absolute first moment, including on the last wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Filter Finset Real WordJet PowerSeries Network TreeJet TreeJet.Physical
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {δ η M K A₀ C b₀ D q : ℝ}

variable {inside : κ → J → ℝ} {outside : κ → (I → ℝ) → ℝ}
    (h : Matched ν Q T R P z B m M δ η F G inside outside)
    (he : Height.Effective e ν A₀ C b₀ B m F G)
local notation "H" => Cut.Lattice.gate e ν F G
local notation "W" => Scalar.sweep Q T R H inside outside
local notation "V" => T.reference P z m (B*m)
local notation "U" => R.reference P z n m

include h he

theorem observed (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K)
    (hn : m ≤ n) :
    prediction (T.shifted P z ((W) f)) n ≤
      prediction (erase e ν F G (input h.source f)).val n +
        (η*K + drag κ M C*δ*prediction (R.shifted P z f) m) := by
  let X := input h.source f
  have hn' := h.valid.trans_le hn
  refine physical_price (erase e ν F G X).property.1 (T.shifted_bounded P z _) ?_
  rw [remove_eq]
  change prediction (remove X.val _ _ - T.shifted P z (fun y =>
    Q.average T R f y - ∑ i, matrix H (fun j => outside j f) i * inside i y)) n ≤ _
  rw [shifted_remove]
  refine (remove_price X.property.1 (T.shifted_bounded P z _)
    (fun i => (F i).property.1) (fun i => T.shifted_bounded P z (inside i))
    (h.paid.transfer h.valid hn f hK hf) (fun i => h.column i n hn)
    (fun i => ordinary_price hn' _ (h.cap i)) (uniform he X)
    (fun i => matrix_change he (h.row f) i)).trans_eq ?_
  change _ + Fintype.card κ * ((span κ * ((2*C+1)*prediction (R.shifted P z f) m))*δ +
    span κ * (δ*prediction (R.shifted P z f) m)*M) = _
  unfold drag
  ring

theorem rate (n l : ℕ) (hl : m ≤ l)
    (b : ℝ) (hw : ∀ X : Test m, prediction (erase e ν F G X).val l ≤ b * prediction X.val m)
    (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) :
    prediction (T.shifted P z ((W) f)) l ≤
      (b + drag κ M C*δ)*(R.reference P z n m).outer f + η*K := by
  refine (observed h he f hK hf hl).trans
    ((add_le_add (hw (input h.source f)) le_rfl).trans_eq ?_)
  change b*prediction (R.shifted P z f) m + _ =
    _*prediction (R.shifted P z f) m + _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
