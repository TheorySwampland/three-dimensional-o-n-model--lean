module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Stationary

/-! Control one-width magnetic report tensors and their covariance under Euclidean motions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Collision (State moment Window)
open Equator.Rigid (line)
open Equator.Rigid.Special
open Equator.Rigid.Special.Pair.Physical (localWindow)
open Equator.Rigid.Special.Axis.Divergence.Field (cap)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response (mesh)
open Stress StatisticalMechanics.PhaseDiagram
open Root.Gaussian.Read (boxMass boxMass_pos unitMass)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S)

open Equator.Rigid.Special.Pair.Physical (ordinary)
open Equator.Rigid.Special.Axis.Divergence.Field (entry)
open Stress.Shear.Net (Space localSpace)
open scoped InnerProductSpace Matrix

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) {M : ℝ} (hM : 1 ≤ M)

section

include hS hg hη hc hC hQ hM

theorem design (ε : Spacing) (x : Point 2) :
    Design Q (Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x) x (203*ε.val*M)
      (Signal.rate (cap W k)) (max 2 (cap W k)) M where
  measurable := Sensor.measurable_table _ _ _ _ _ _ _ _
  valid t := {
    rate := Signal.rate_pos _
    bound := one_le_two.trans (le_max_left ..)
    signal u := control hS hg hη hc hC hQ W k hk t.2.1 (H.range _ _) none u.2 ε _
    velocity i b j := control hS hg hη hc hC hQ W k hk t.2.1 (H.range _ _) (some b) j ε _ }
  supported := Sensor.supported _ H k hk M 3 ε x hM
  scale := hM
  origin t := by
    simp only [Sensor.table,Table.scalar,Grid.Net.origin,Grid.Net.relative,
      show Grid.embed 0 = 0 by ext; simp [Grid.embed],smul_zero,Grid.turn_zero]
  colored _ := Table.colored_scalar _ _ _ _

/-- The functional depends on the field in a small ball, and its norm is
at most a fixed power of the inverse width. -/
theorem entry_local (ε : Spacing) (x : Point 2) (i j : Fin 3) :
    entry Q W H k hk M ε x i j ∈ localSpace Q x (203*ε.val*M) ∧
      ‖entry Q W H k hk M ε x i j‖ ≤
        (Sensor.factor k (Signal.rate (cap W k)) (max 2 (cap W k)) * 360) * ε.val⁻¹^3 * M^24 := by
  have h := design hS hg hη hc hC hQ W H k hk hM ε x
  have hr := Reheat.family_regularLaw hS hQ
  have hv := h.affine_bound (C := 2) two_pos.le (Grid.entry_bound i j)
  obtain ⟨h₁,h₂⟩ := hv.local_plan hr (Grid.Net.law H).toMeasure (Sensor.intensity k ε)
  refine ⟨h₁,h₂.trans ?_⟩
  have h₃ := Sensor.layer_cost hk (Signal.rate_pos (cap W k)) (one_le_two.trans (le_max_left 2 (cap W k)))
    hM (by norm_num : (0:ℝ) ≤ 360) ε 0
  simp only [pow_zero,mul_one] at h₃
  rw [show (180:ℝ)*2 = 360 by norm_num]
  exact h₃

theorem entry_trace (ε : Spacing) (x : Point 2) : ∑ i, entry Q W H k hk M ε x i i = 0 := by
  have h := design hS hg hη hc hC hQ W H k hk hM ε x
  have hr := Reheat.family_regularLaw hS hQ
  let L := h.affineHom hr (Grid.Net.law H).toMeasure (Sensor.intensity k ε)
  change (∑ i, L (Grid.entry i i)) = 0
  rw [← map_sum,Report.entry_sum,map_zero]

theorem entry_inner (ε : Spacing) (x y : Point 2) (i j l m : Fin 3) :
    ⟪entry Q W H k hk M ε x i j,entry Q W H k hk M ε y l m⟫_ℝ =
      ordinary Q (localWindow W Q ε.val) H k hk M ε x y i j l m := by
  have hr := Reheat.family_regularLaw hS hQ
  obtain ⟨_,hx⟩ := (design hS hg hη hc hC hQ W H k hk hM ε x).affine_plan (Grid.entry i j)
  obtain ⟨_,hy⟩ := (design hS hg hη hc hC hQ W H k hk hM ε y).affine_plan (Grid.entry l m)
  dsimp only [entry,Report.tensor,affinePlan,ordinary]
  rw [hx.inner_plan hr]
  conv_rhs => rw [sq,mul_assoc,← integral_const_mul]
  refine congrArg (Sensor.intensity k ε * ·) (integral_congr_ae (ae_of_all _ fun t => ?_))
  dsimp only
  rw [real_inner_comm,hy.inner_plan hr]
  refine congrArg (Sensor.intensity k ε * ·) (integral_congr_ae (ae_of_all _ fun u => ?_))
  dsimp only
  rw [real_inner_comm]
  symm
  apply Report.Public.continuum_inner
  intro b
  cases b
  · exact hx.reading_ae hr t
  · exact hy.reading_ae hr u

end

open Critical.Interaction
open QFTInfra.WightmanAxiom (JointDistribution)
open Equator.Rigid.Special.Report
open Selection.Letter.Packet.Field.Annulus (move moveEquiv)
open Equator.Rigid.Special.Axis.Divergence.Field (Covariant motion_move)

open Equator.Rigid.Special.Axis.Divergence.Field (frame_id shift_sample)

include hS hg hη hc hC hQ hM in
theorem entry_move (hm : ∀ x, MeasurePreserving (move x) Q.toMeasure Q.toMeasure)
    (ε : Spacing) (x : Point 2) (i j : Fin 3) :
    Lp.compMeasurePreservingₗᵢ ℝ (move x) (hm x) (entry Q W H k hk M ε 0 i j) =
      entry Q W H k hk M ε x i j := by
  let D := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε 0
  let E := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x
  let P := (Grid.Net.law H).toMeasure
  have hr := Reheat.family_regularLaw hS hQ
  have h₀ := design hS hg hη hc hC hQ W H k hk hM ε 0
  have hx := design hS hg hη hc hC hQ W H k hk hM ε x
  obtain ⟨_,h₁⟩ := h₀.affine_plan (Grid.entry i j)
  obtain ⟨_,h₂⟩ := hx.affine_plan (Grid.entry i j)
  have hθ : MeasurePreserving (moveEquiv x) Q.toMeasure Q.toMeasure := hm x
  have hτ : MeasurePreserving (MeasurableEquiv.refl _) P P := MeasurePreserving.id P
  refine plan_map h₁ h₂ hr hτ hθ ?_ (Sensor.intensity k ε)
  intro z ω
  have hs (l j ω) : (D z).S (l,j) (moveEquiv x ω) = (E z).S (l,j) ω := by
    simp only [D,E, Sensor.table, Table.S, Table.scalar, Sensor.position, zero_add]
    exact shift_sample k hk _ ε _ _ _ _ x j ω
  have hv (l b j ω) : (D z).V l b j (moveEquiv x ω) =
      ∑ c, frame 1 b c * (E z).V l c j ω := by
    simp only [frame_id, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [D,E, Sensor.table, Table.V, Table.scalar, Sensor.position, zero_add]
    exact shift_sample k hk _ ε _ _ _ _ x j ω
  have he := root_frame (Q := 1) (by simp) (T := D z) (U := E z) rfl
    (fun l => by rw [Matrix.one_mulVec]; rfl) hθ hs hv (h₀.valid z) (hx.valid z)
    (Grid.entry i j) M ω
  rw [one_mul, Matrix.transpose_one, mul_one] at he
  exact he

include hS hg hη hc hC hQ hM in
private theorem entry_turn_zero {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (hw : Reconstructs Q N J)
    (ε : Spacing) (O : Tensor) (hO : Oᵀ * O = 1) (i j : Fin 3) :
    Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO)
      (motion_preserving 0 O hO (Reheat.family_regularLaw hS hQ) hw)
      (entry Q W H k hk M ε 0 i j) = Parity.rotate O (entry Q W H k hk M ε 0) i j := by
  let D := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε 0
  let P := (Grid.Net.law H).toMeasure
  let t := Sensor.intensity k ε
  have hr := Reheat.family_regularLaw hS hQ
  have he := design hS hg hη hc hC hQ W H k hk hM ε 0
  let L := strain he hr P t
  have hθ := motion_preserving 0 O hO hr hw
  obtain ⟨_,h₁⟩ := he.affine_plan (Grid.entry i j)
  obtain ⟨_,h₂⟩ := he.affine_plan (O * Grid.entry i j * Oᵀ)
  have ht (z : Grid.Net.Public H) (ω : Field 2) :
      (D z).rootRead Q M (affine D (Grid.entry i j) z) (motion 0 O hO ω) =
        (D (Channel.act hO H z)).rootRead Q M
          (affine D (O * Grid.entry i j * Oᵀ) (Channel.act hO H z)) ω :=
    root_frame (T := D z) (U := D (Channel.act hO H z))
      hO rfl (Channel.pos hO _ H k hk M 3 ε z) hθ
      (Channel.signal hO _ H k hk M 3 ε z) (Channel.velocity hO _ H k hk M 3 ε z)
      (he.valid z) (he.valid (Channel.act hO H z)) (Grid.entry i j) M ω
  have hr' : Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) hθ (entry Q W H k hk M ε 0 i j) =
      L (O * Grid.entry i j * Oᵀ) :=
    plan_map h₁ h₂ hr (Channel.preserving hO H) hθ ht t
  rw [hr',entry_turn hO]
  simp only [map_sum,map_smul,Parity.rotate]
  rfl

include hS hg hη hc hC hQ hM in
theorem entry_turn (hm : ∀ x, MeasurePreserving (move x) Q.toMeasure Q.toMeasure)
    (ε : Spacing) (O : Tensor) (hO : Oᵀ * O = 1)
    (hθ : MeasurePreserving (motion 0 O hO) Q.toMeasure Q.toMeasure) (x : Point 2) (i j : Fin 3) :
    Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) hθ (entry Q W H k hk M ε x i j) =
      Parity.rotate O (entry Q W H k hk M ε (O *ᵥ x)) i j := by
  obtain ⟨N,J,hw⟩ := Reheat.family_reconstructs hS hQ
  have h₀ := entry_turn_zero hS hg hη hc hC hQ W H k hk hM hw ε O hO i j
  have hcomp (Y : Space Q) : Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) hθ
      (Lp.compMeasurePreservingₗᵢ ℝ (move x) (hm x) Y) =
        Lp.compMeasurePreservingₗᵢ ℝ (move (O *ᵥ x)) (hm (O *ᵥ x))
          (Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) hθ Y) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℝ (move x) (hm x) Y) hθ,
      hθ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving Y (hm x)),
      Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) hθ Y) (hm (O *ᵥ x)),
      (hm (O *ᵥ x)).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving Y hθ)] with ω h₁ h₂ h₃ h₄
    refine h₁.trans (h₂.trans (Eq.trans ?_ (h₃.trans h₄).symm))
    exact congrArg (⇑Y) (motion_move O hO x ω)
  have hmove := fun y => entry_move hS hg hη hc hC hQ W H k hk hM hm ε y
  rw [← hmove x i j,hcomp,h₀]
  simp only [Parity.rotate,map_sum,map_smul,hmove]

include hS hg hη hc hC hQ hM in
theorem covariant (ε : Spacing) :
    Covariant Q (entry Q W H k hk M ε) := by
  have hm := Surface.stationary hS hQ
  obtain ⟨N,J,hw⟩ := Reheat.family_reconstructs hS hQ
  have ht (O : Tensor) (hO : Oᵀ * O = 1) :=
    Stress.Shear.Net.Law.motion_preserving 0 O hO (Reheat.family_regularLaw hS hQ) hw
  refine ⟨hm,ht,fun x y i j => ?_,fun O hO x i j =>
    entry_turn hS hg hη hc hC hQ W H k hk hM hm ε O hO (ht O hO) x i j⟩
  have h := entry_move hS hg hη hc hC hQ W H k hk hM hm ε
  rw [← h y,← h (x+y)]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℝ (move y) (hm y)
      (entry Q W H k hk M ε 0 i j)) (hm x),
    (hm x).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving (entry Q W H k hk M ε 0 i j) (hm y)),
    Lp.coeFn_compMeasurePreserving (entry Q W H k hk M ε 0 i j) (hm (x+y))] with ω h₁ h₂ h₃
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  exact congrArg (⇑(entry Q W H k hk M ε 0 i j)) ((Selection.Letter.Packet.Field.Annulus.move_add y x ω).trans
    (by rw [add_comm]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry
end
