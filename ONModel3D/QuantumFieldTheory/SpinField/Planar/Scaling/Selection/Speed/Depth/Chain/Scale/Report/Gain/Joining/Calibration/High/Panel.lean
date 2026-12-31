module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Query
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Raw

/-! The template list may be larger than the retained low band. A
right inverse of the projected column is enough for matching. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Network.Flow.Slot

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

structure Panel (h : Room F u η γ) (p : Placement F u)
    (H U : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  t : H →L[ℝ] H
  f : V →L[ℝ] H
  g : H →L[ℝ] V
  D : Block κ
  a : ℝ
  L : ℝ
  α : ℝ
  β : ℝ
  π : H →L[ℝ] U
  i : U →L[ℝ] H
  embed : U →L[ℝ] V
  r : E →L[ℝ] V
  v : ListTable κ
  positive : 0 < a
  radius : a*γ ≤ L
  project : ∀ y, π (f (embed y)) = y
  retract : ∀ y, π (i y) = y
  injective : Function.Injective i
  control : Flow.Control t f g D L
  split : Split ((a*γ) • t) (i.comp π) α β
  direct : atLevel 0 v = g.comp f
  ladder : ∀ n, atLevel (n+1) v = rung F a (n+1) • marked t f g D n
  read : ∀ n, r.comp ((a • h.advance n).comp (p.column η)) =
    (a*γ)^(n+1) • marked t f g D n
  unit : IsUnit (1 - Line.move 1 ((a*γ) • t))

namespace Panel

variable (m : Panel h p H U)

omit [CompleteSpace H] in
include m in
theorem finite : FiniteDimensional ℝ U := by
  refine FiniteDimensional.of_injective m.embed.toLinearMap ?_
  intro x y he
  exact (m.project x).symm.trans ((congrArg (fun z => m.π (m.f z)) he).trans (m.project y))

def Q := query h m.π ((m.a*γ) • m.t) m.f m.g m.D m.a m.v m.r
def S := (p.column η).comp m.embed
def lift := raw h p m.a m.D m.r
def remnant := residual h p m.a m.v m.r
def gain := ‖kernel h p m.a m.v m.r‖

omit [CompleteSpace H] in
theorem denominator_base :
    denominator F γ m.v = base m.t m.f m.g m.D (m.a*γ) :=
  High.denominator_eq F h.radius.le h.small m.v m.direct m.ladder

theorem invertible : IsUnit (denominator F γ m.v) :=
  High.unit F h.radius h.small m.positive m.radius m.v m.direct m.ladder m.control m.unit

theorem project_S (y : U) : m.Q (m.S y) = y := by
  have he := query_column h p m.control m.positive m.radius m.split m.v m.denominator_base
    m.π m.i m.injective (fun _ => rfl) m.r m.invertible m.read
  change (m.Q.comp (p.column η)) (m.embed y) = _
  unfold Q
  rw [he,ContinuousLinearMap.comp_apply,m.project]

theorem decompose (x y : E) (n : ℕ) (hy : m.i (m.Q y) = (m.t^n) (m.i (m.Q x))) :
    m.lift n x = m.remnant n x + (y - m.remnant 0 y) := by
  have hd (b : V) : m.D (m.g.comp m.f b) = b :=
    congrArg (fun L : Block κ => L b) m.control.dual
  have hz := m.denominator_base
  rw [base,column_series h p m.r _ m.read] at hz
  refine raw_eq h p m.positive m.invertible hd hz x y n ?_
  have hp (b : E) : ∀ j ≤ (0:ℤ), base m.t m.f m.g m.D (m.a*γ) (relay h m.a m.v m.r b) j = 0 := by
    rw [← m.denominator_base]
    exact relay_past h m.v m.r m.a m.invertible b
  refine align m.control (mul_pos m.positive h.radius).le m.radius m.split _ _ n
    (hp x) (hp _) ?_
  let R := state ((m.a*γ) • m.t) m.f m.g m.D
  have he (b : E) : (m.i.comp m.π) (R (relay h m.a m.v m.r b) 0) = -m.i (m.Q b) := by
    change m.i (m.π _) = -m.i (-m.π _)
    rw [map_neg,neg_neg]
    rfl
  rw [he,he,map_smul m.Q,map_smul m.i,hy,smul_pow,_root_.smul_apply,map_neg,smul_neg]

theorem high (n : ℕ) (x : E) (hx : m.Q x = 0) :
    ‖m.lift n x‖ ≤ m.gain * ((m.a*γ)⁻¹)^n * ‖x‖ := by
  rw [m.decompose x 0 n (by simp [hx]),map_zero,sub_zero,add_zero]
  exact (m.remnant n).le_of_opNorm_le (residual_le h p m.v m.r m.positive n) _

end Panel
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
