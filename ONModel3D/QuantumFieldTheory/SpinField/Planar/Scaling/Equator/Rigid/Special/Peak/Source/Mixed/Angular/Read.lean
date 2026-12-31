module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Dilate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real scalar measurements at arbitrary positive time all
come from a single homogeneous holomorphic slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open Peak.Wall.Width (Reading output)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Insertion (axisSite)
open Displacement (step)
open WallFilter.Shift (Sliding tangent)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Geometry.Pulse (plane)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} {k : Fin 3} {a b : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {C : Frame P (u : Filter ℕ)} {j : P.E →ₗᵢ[ℝ] H}
    {M : Translation H} {x : H}

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Geometry.Wedge renaming Point → SpacePoint
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Dilation (Continues along)
open Thermal.Dose.Transport.Physical (unitRadial Heats)
open WallFilter (layer)
open WallFilter.Ray (bend)
open WallFilter.Cone (Direction)
open Angle (LocalPositive)
attribute [local instance] InnerProductSpace.complexToReal

variable {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {v w : SpacePoint} {A B D : TubeAxis H} {f : ℂ → ℂ}

theorem scaled (hM : ∀ r v y, l r (M.op v y) = M.op (exp r • v) (l r y))
    (ha : 0 < a) (z : ℝ) (v : SpacePoint) (x : H) (J : Conjugation H) (p : ℝ → H →L[ℂ] H) :
    (⟪atWall J l p 3 (1/2) x,M.op (z • v) (atWall J l p 3 (1/2) x)⟫_ℂ).re =
    a^6 * (⟪atWall J l p 3 (a/2) x,M.op ((a*z) • v) (atWall J l p 3 (a/2) x)⟫_ℂ).re := by
  have hu := output_dilate J l p ha (by norm_num : (0:ℝ)<1/4) x
  rw [show (2:ℝ)*(1/4)=1/2 by norm_num,show 2*(a*(1/4))=a/2 by ring] at hu
  change l (log a) (atWall J l p 3 (1/2) x) = a^3 • atWall J l p 3 (a/2) x at hu
  rw [← (l (log a)).inner_map_map,hM,Real.exp_log ha,smul_smul,hu,
    ContinuousLinearMap.map_smul_of_tower,← RCLike.re_to_complex,← real_inner_eq_re_inner ℂ,
    real_inner_smul_left,real_inner_smul_right,real_inner_eq_re_inner ℂ,RCLike.re_to_complex]
  ring

theorem measured_sample (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hc : Current.BoundedTwist) (hx : Scalar u t X) (G : Table u ν t X)
    (hs : Sliding C (terminal ∘ t) j M) (hk : k ≠ 2)
    (hl : Label C (terminal ∘ t) j J l p X 3 x)
    (hM : ∀ r v y, l r (M.op v y) = M.op (exp r • v) (l r y))
    (hf : AnalyticOnNhd ℂ f Angle.strip)
    (he : ∀ z : ℝ, f z = ((⟪atWall J l p 3 (1/2) x,
      M.op (z • plane (tangent k)) (atWall J l p 3 (1/2) x)⟫_ℂ).re : ℂ)) :
    Sample G k f := by
  refine sample hk hf fun a ha z hz => ?_
  have hb : a*z < a/2/512 := by
    have h₁ := mul_lt_mul_of_pos_left hz.2 ha
    linarith
  rw [he,scaled hM ha,actual hν ht hc hx G hs hk ha (hl.read _ (half_pos ha))
    (mul_pos ha hz.1) hb]
  rfl

variable [CompleteSpace H]

theorem slice (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hc : Current.BoundedTwist) (hx : Scalar u t X) (G : Table u ν t X)
    (hs : Sliding C (terminal ∘ t) j M) (hk : k ≠ 2)
    (hl : Label C (terminal ∘ t) j J l (heat D) X 3 x)
    (hM : ∀ r v y, l r (M.op v y) = M.op (exp r • v) (l r y))
    (ha : Continues A (along M v)) (hb : Continues B (along M w))
    (hd : Continues D (along M (v+w))) (hv : v-w = plane (tangent k))
    (h : Direction J l (heat D) (heat A) (heat B)) :
    ∃ f : ℂ → ℂ, Angle.Slice f ∧ Sample G k f ∧ LocalPositive (fun x => f x) ∧
      ∀ z : ℝ, f z = ((⟪atWall J l (heat D) 3 (1/2) x,
        M.op (z • (v-w)) (atWall J l (heat D) 3 (1/2) x)⟫_ℂ).re : ℂ) := by
  let y := fun s => atWall J l (heat D) 3 s x
  have ht' (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      heat D (r/2) (y ((1-r)/2)) = y (1/2) := by
    unfold y
    rw [atWall_heat h.heats hl.mem_layer (by linarith [hr.2]) (half_pos hr.1).le,
      show (1-r)/2 + r/2 = 1/2 by ring]
  have hm : 0 < ‖bend J l (heat D) 1 x‖+1 := by positivity
  have hy (s : ℝ) (hs : 0 < s) : ‖y s‖ ≤ (‖bend J l (heat D) 1 x‖+1)/s^3 := by
    unfold y
    rw [atWall_norm hs]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  obtain ⟨f,hf,hb',he,hr⟩ := even_axis ha hb hd y ht' hm hy
  have hg := measured_sample hν ht hc hx G hs hk hl hM hf (by rw [← hv]; exact hr)
  refine ⟨f,⟨hf,hb',?_,fun z => he z,hg.reciprocal hν ht hx hk⟩,hg,local_axis hr,hr⟩
  intro z
  rw [hr,Complex.ofReal_im]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
