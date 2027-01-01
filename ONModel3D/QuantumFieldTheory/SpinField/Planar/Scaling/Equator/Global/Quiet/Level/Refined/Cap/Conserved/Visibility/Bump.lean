module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Extend

/-! A product mollifier for an upper-half point word can be chosen inside the same open half of the ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility

open Critical QFTInfra.Foundation Filter MeasureTheory
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial (Good state)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom Interior packet radial raw)
open Plane.Vertex (Joint unit chart)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {a : Test Q c} {n : ℕ}
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
variable (s : Radial.System Q Δ)


open Metric
open Stress.Multiple.Expansion.Window (Valid window bump_valid)
open Current.Lattice.Identify (Upward upward_open)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest configBump configBump_support
    configBump_mass configBump_integrable configBump_nonneg)

variable {x : Config 2 n} {r ε : ℝ}

theorem bump_upper (hr : 0 < r) (hb : ∀ y ∈ closedBall x r, Good y ∧ Upward y)
    (i : Fin n) : Upper (unitBumpTest (x i) r hr) := by
  have hf := bump_valid hr (x := x) (fun y hy => (hb y hy).1)
  have hm := isUnitBumpAt_unitBumpTest (x i) r hr
  refine ⟨hf.compact i,hm.nonneg,fun y hy => ⟨?_,(hf.inside i _ hy).2⟩⟩
  have he : y ∈ closedBall (x i) r := closure_minimal hm.support isClosed_closedBall hy
  let z : Config 2 n := Function.update x i y
  have hz : z ∈ closedBall x r := by
    rw [mem_closedBall,dist_pi_le_iff hr.le]
    intro k
    by_cases hk : k = i
    · subst k
      simpa [z] using mem_closedBall.mp he
    simpa [z,hk] using hr.le
  simpa [z] using (hb z hz).2 i

include s in
theorem approach (hx : Good x) (hu : Upward x) (hε : 0 < ε) :
    ∃ f : Fin n → RealTest, Valid f ∧ (∀ i, Upper (f i)) ∧
      dist (window G₀ Δ (fun _ => 0) f) (state G₀ Δ (fun _ => 0) x) < ε := by
  let l : Fin n → Fin 2 := fun _ => 0
  have hs := (Stress.Insertion.Radial.state_smooth s.geometry.conformal l hx).continuousAt.tendsto
  have he := Metric.tendsto_nhds.mp hs (ε / 2) (half_pos hε)
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hx.eventually ((upward_open n).mem_nhds hu)) he)
  have hf := bump_valid hr (x := x) (fun y hy => (hb hy).1.1)
  let w := configBump x r hr
  let v := state G₀ Δ l x
  have hw : Integrable w := configBump_integrable x r hr
  have hm : ∫ y, w y = 1 := configBump_mass x r hr
  have ht : Integrable (fun y => w y • state G₀ Δ l y) :=
    Stress.Multiple.Expansion.Window.integrable s.geometry.conformal l hf
  refine ⟨_,hf,bump_upper hr (x := x) (fun _ hy => (hb hy).1),?_⟩
  rw [dist_eq_norm]
  change ‖(∫ y, w y • state G₀ Δ l y) - v‖ < ε
  have hv : ∫ y, w y • v = v := by rw [integral_smul_const,hm,one_smul]
  rw [← hv,← integral_sub ht (hw.smul_const v)]
  have hbound (y : Config 2 n) :
      ‖w y • state G₀ Δ l y - w y • v‖ ≤ w y * (ε/2) := by
    by_cases hy : w y = 0
    · simp [hy]
    have hd : dist (state G₀ Δ l y) v < ε/2 :=
      (hb (configBump_support x r hr (Function.mem_support.mpr hy))).2
    have hp : 0 ≤ w y := configBump_nonneg x r hr y
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hp,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hd.le hp
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.mul_const (ε/2))
    (.of_forall hbound)) ?_
  rw [integral_mul_const,hm,one_mul]
  exact half_lt_self hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
