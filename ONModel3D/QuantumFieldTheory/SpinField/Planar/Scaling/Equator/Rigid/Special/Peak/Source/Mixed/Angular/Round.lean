module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The diagonal reflection test supplies the missing sign in the
homogeneous slice. The exact spatial norm forces the first raised
vector to be annihilated by the temporal lowering. -/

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

theorem shape (hx : Angle.Slice f) (ha : LocalPositive (fun t => f t))
    (hd : LocalPositive (Angle.diagonal f))
    (hr : ∀ t : ℝ, f t = ((⟪x,M.op (t • v) x⟫_ℂ).re : ℂ)) (t : ℝ) :
    (⟪x,M.op (t • v) x⟫_ℂ).re = ‖x‖^2/(1+t^2)^3 := by
  have h₀ := hr 0
  rw [Complex.ofReal_zero,zero_smul,M.zero,one_apply_eq_self,
    ← RCLike.re_to_complex,← real_inner_eq_re_inner ℂ,real_inner_self_eq_norm_sq] at h₀
  have he := Angle.round hx ha hd t
  rw [hr,h₀,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_pow,← Complex.ofReal_div] at he
  exact Complex.ofReal_injective he

variable [CompleteSpace H]

theorem raised (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hc : Current.BoundedTwist) (hx : Scalar u t X) (G : Table u ν t X)
    (hs : Sliding C (terminal ∘ t) j M) (hk : k ≠ 2)
    (hl : Label C (terminal ∘ t) j J l (heat D) X 3 x)
    (hM : ∀ r v y, l r (M.op v y) = M.op (exp r • v) (l r y))
    (ha : Continues A (along M v)) (hb : Continues B (along M w))
    (hd : Continues D (along M (v+w))) (hv : v-w = plane (tangent k))
    (h : Direction J l (heat D) (heat A) (heat B))
    (hz : WallFilter.Cone.fall J l (heat D) x = 0)
    (hp : LocalPositive (fun z => (G.H 2 ![none,none] (pair k (1-z) (1+z)) : ℂ))) :
    WallFilter.Cone.fall J l (heat D) ((WallFilter.Action.horizontal h).up x) = 0 := by
  obtain ⟨_,hf,he,hloc,hr⟩ := slice hν ht hc hx G hs hk hl hM ha hb hd hv h
  have hm := hl.mem_layer
  norm_num at hm
  exact atWall_saturated ha hb h hm (WallFilter.Cone.branch hd) hz
    (shape hf hloc (he.diagonal hp) hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
