module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

/-! The entries of the report tensor move with the field under translations and
orthogonal transformations. No scale invariance of the law is used. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical Critical.Interaction NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Collision (State)
open Pair.Physical (localWindow)
open StatisticalMechanics.PhaseDiagram
open QFTInfra.WightmanAxiom (JointDistribution)
open Report
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response (mesh)
open Selection.Letter.Packet.Field.Annulus (move moveEquiv)
open scoped Topology InnerProductSpace Matrix

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) {M : ℝ} (hM : 1 ≤ M)

private theorem frame_id (b c : Chain.Label) :
    frame 1 b c = if c = b then 1 else 0 := by
  simp [frame,Matrix.one_apply,Prod.ext_iff,ite_and,eq_comm (a := c.1)]

private theorem shift_sample (V : Grid.Window) (a : Spacing) (g : SpinGroup 3) (u : ℝ)
    (b : Option Chain.Label) (q x : Point 2) (j : Fin 2) (ω : Field 2) :
    move x ω (componentTest (N := 2) j (Sensor.sample V k hk g u b 3 a q)) =
      ω (componentTest (N := 2) j (Sensor.sample V k hk g u b 3 a (x+q))) := by
  refine congrArg ω ?_
  apply SchwartzMap.ext
  intro y
  change componentTest (N := 2) j (Sensor.sample V k hk g u b 3 a q) (y - x) = _
  erw [componentTest_apply, componentTest_apply, Sensor.sample_apply, Sensor.sample_apply,
    sub_add_eq_sub_sub]

include hν hS hp hn hl hQ hM in
theorem entry_move (hm : ∀ x, MeasurePreserving (move x) Q.toMeasure Q.toMeasure)
    (ε : Spacing) (x : Point 2) (i j : Fin 3) :
    Lp.compMeasurePreservingₗᵢ ℝ (move x) (hm x) (entry Q W H k hk M ε 0 i j) =
      entry Q W H k hk M ε x i j := by
  let D := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε 0
  let E := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x
  let P := (Grid.Net.law H).toMeasure
  have hr := FirstZero.cluster_regular hν hS hp hQ
  have h₀ := design hν hS hp hn hl hQ W H k hk hM ε 0
  have hx := design hν hS hp hn hl hQ W H k hk hM ε x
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

private theorem entry_turn_zero {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (hw : Reconstructs Q N J) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hM : 1 ≤ M)
    (ε : Spacing) (O : Tensor) (hO : Oᵀ * O = 1) (i j : Fin 3) :
    Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO)
      (motion_preserving 0 O hO (FirstZero.cluster_regular hν hS hp hQ) hw)
      (entry Q W H k hk M ε 0 i j) = Parity.rotate O (entry Q W H k hk M ε 0) i j := by
  let D := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε 0
  let P := (Grid.Net.law H).toMeasure
  let t := Sensor.intensity k ε
  have hr := FirstZero.cluster_regular hν hS hp hQ
  have he := design hν hS hp hn hl hQ W H k hk hM ε 0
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

theorem motion_move (O : Tensor) (hO : Oᵀ * O = 1) (x : Point 2) (ω : Field 2) :
    move x (motion 0 O hO ω) = motion 0 O hO (move (O *ᵥ x) ω) := by
  apply ContinuousLinearMap.ext
  intro f
  change ω _ = ω _
  refine congrArg ω (SchwartzMap.ext fun y => ?_)
  change pull 0 Oᵀ _ (SchwartzMap.compSubConstCLM ℝ x f) y =
    SchwartzMap.compSubConstCLM ℝ (O *ᵥ x) (pull 0 Oᵀ (transpose_orthogonal O hO) f) y
  simp only [pull_apply,SchwartzMap.compSubConstCLM_apply,sub_zero,add_zero]
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hO,Matrix.one_mulVec]

include hν hS hp hn hl hQ hM in
theorem entry_turn (hm : ∀ x, MeasurePreserving (move x) Q.toMeasure Q.toMeasure)
    (ε : Spacing) (O : Tensor) (hO : Oᵀ * O = 1)
    (hθ : MeasurePreserving (motion 0 O hO) Q.toMeasure Q.toMeasure) (x : Point 2) (i j : Fin 3) :
    Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) hθ (entry Q W H k hk M ε x i j) =
      Parity.rotate O (entry Q W H k hk M ε (O *ᵥ x)) i j := by
  obtain ⟨N,J,hw⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hQ
  have h₀ := entry_turn_zero W H k hk hw hν hS hp hn hl hQ hM ε O hO i j
  have hc (Y : Space Q) : Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) hθ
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
  have hmove := fun y => entry_move hν hS hp hn hl hQ W H k hk hM hm ε y
  rw [← hmove x i j,hc,h₀]
  simp only [Parity.rotate,map_sum,map_smul,hmove]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
