module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Edge

/-! Each side of a cut receives its opposite volume, unit correction, far end and tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [MeasurableSpace κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ} (A : Motor F N r o)
    {H : Family → Sphere → J}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (h : ∀ {a : Family × Sphere}, Room.SoundAt F N F.bound a → atPlace u x D M π T A.density a = H a.1 a.2)
    (hz : ∀ {w : Family}, Room.Proper F w → w.1 = 0 →
      ∀ g : Sphere, (∃ l : ℤ, g.2.val = F.period^l) → H w g = 0)
    (ha : Room.Ample F N F.bound) (hf : Fit F) (hp : Slot.Placement F (1/3))

open Motor (capped measurable_capped opposite measurableSet_opposite)
variable {w : Family} {q : Sphere}

variable [Fintype κ] [DiscreteMeasurableSpace κ] (k : Bool) (b : Fin F.ends.count)
    (p : Hulled)

local notation "R₀" => Separated.Quotient D M
local notation "A₀" => result D M π T u x
local notation "V₀" => A.sideTerm k b
local notation "Z₀" => word D M π o u x
local notation "X₀" => row (R := R₀) π T (read o u x D M A.drift)

include ha

omit [Fintype κ] [DiscreteMeasurableSpace κ] [MeasurableSpace κ] in
include hf in
theorem shut (o : F.Tables) (W : Family → ℝ) :
    (Motor.shut o k b).form W p = W (capped F k b p) := by
  rw [Motor.shut,paid,one_mul]
  · rfl
  exact ha.cap_price hf k b p.1 p.2

include hx h₀

theorem side_volume : A₀ (V₀ none) p = A₀ (cap A k b) p := by
  rw [Motor.sideTerm,← one_smul ℝ (A₀ (cap A k b) p)]
  apply result_scale D M π T hx h₀
  intro i W
  rw [paid]
  · rfl
  change |(1:ℝ)| * ((F.hulledRow r).amp (p,i) * 1) * _ ≤ _
  rw [mul_one]
  exact Room.same_weight (F.hulledRow r) (m := fun _ => 1) (p := (p,i))
    (abs_one.trans_le ha.bounds.one)

include hf

theorem side_normal : A₀ (V₀ (some none)) p = (-((Motor.word F k b).size : ℝ)) • (Z₀ (capped F k b p) * X₀) := by
  let v := A.drift.pull (Prod.snd : Hulled × Fin r → Fin r) measurable_snd
  rw [Motor.sideTerm]
  refine result_product D M π T hx h₀ _ p v p (-((Motor.word F k b).size : ℝ))
    (Mark.datum_analytic o u hx (capped F k b p)) ?_
  intro i z
  unfold scalar
  rw [paid]
  · exact congrArg (fun a => -((Motor.word F k b).size : ℝ) * (a * A.drift.form (chart o u x z) i))
      (shut ha hf k b p o (chart o u x z))
  exact Room.same_weight (F.hulledRow r) (m := fun _ => -((Motor.word F k b).size : ℝ)) (p := (p,i)) (ha.word_price k b)

theorem side_hull :
    A₀ (V₀ (some (some none))) p =
      (if k then (1:ℝ) else 0) • A₀ A.away (capped F k b p,Motor.hull F N p.2) := by
  rw [Motor.sideTerm]
  apply result_scale D M π T hx h₀
  intro i W
  cases k
  · conv_rhs => rw [ite_eq_right (by decide : ¬false = true),zero_mul]
    apply disabled
    exact ite_eq_right (by decide : ¬false = true)
  exact paid W _ _ _ _ (p,i) (ha.hull_price hf true b p.1 p.2)

include hp

theorem side_tip (hw : Room.Pane F k p.1 p.2) (i : Fin (Motor.word F k b).size) :
    A₀ (V₀ (some (some (some i)))) p =
      A₀ A.touch (root (capped F k b p) (Motor.tip F k b i p)) := by
  rw [Motor.sideTerm,← one_smul ℝ (A₀ A.touch _)]
  apply result_scale D M π T hx h₀
  intro j W
  exact paid W _ _ _ _ (p,j) (ha.tip_price hf hp hw b i)

theorem side (hw : Room.Pane F k p.1 p.2) :
    A₀ (A.side k b) p =
      A₀ (cap A k b) p + ((-((Motor.word F k b).size : ℝ)) • (Z₀ (capped F k b p) * X₀) +
        ((if k then (1:ℝ) else 0) • A₀ A.away (capped F k b p,Motor.hull F N p.2) +
          ∑ i, A₀ A.touch (root (capped F k b p) (Motor.tip F k b i p)))) := by
  rw [Motor.side,result_sum D M π T hx h₀,Fintype.sum_option,Fintype.sum_option,Fintype.sum_option,
    side_volume D M π T A hx h₀ ha,side_normal D M π T A hx h₀ ha hf,
    side_hull D M π T A hx h₀ ha hf]
  simp only [side_tip D M π T A hx h₀ ha hf hp k b p hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
