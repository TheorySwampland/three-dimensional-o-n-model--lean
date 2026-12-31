module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Circle
import Mathlib.Tactic.NormNum

/-! Follow a single lattice direction through the null coordinates of
the physical Hilbert space and the two labels measured on its planes. -/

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

open UniqueCFT.Modular.Inclusion (Ground)
open Axis.Dilation (Space Speed dilation_translate)
open WallFilter.Cone (all_angles turned_sum fall)
open Thermal.Dose.Transport.Physical (inversion scaling)
open Equator.Quiet.Level.Corner (Circles)
open WallFilter (Levels)

variable [CompleteSpace H] [CompleteSpace P.E]
    {m : ℕ → ℕ} {y : H} {F : Ground H} {V : ℝ → Motion H}

set_option maxHeartbeats 900000 in
theorem direction (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hc : Current.BoundedTwist) (hx : Scalar u t X) (G : Table u ν t X)
    (hs : Sliding C (terminal ∘ t) j M) (hk : k ≠ 2)
    (S : Space F M V) (r : Speed F M) (hF : Circles F)
    (hL : Levels (unitRadial (inversion r) (scaling r) (heat S.clock)))
    (hm : ∀ i, 0 < m i) (hl : Tendsto (fun i => (m i:ℝ)/terminal (t i)) u (𝓝 0))
    (ho : Label C (terminal ∘ t) j (inversion r) (scaling r) (heat S.clock) X 3 x)
    (hy : Label C (terminal ∘ t) j (inversion r) (scaling r) (heat S.clock)
      (secant (terminal ∘ t) m X k) 4 y)
    (hz : fall (inversion r) (scaling r) (heat S.clock) x = 0)
    (hp : LocalPositive (fun z => (G.H 2 ![none,none] (pair k (1-z) (1+z)) : ℂ))) :
    fall (inversion r) (scaling r) (heat S.clock) y = 0 := by
  obtain ⟨θ,hθ⟩ := coordinates hk
  obtain ⟨U,W,hU,hW,h⟩ := all_angles S r hF hL θ
  have hm' := identify hc (tendsto_terminal.comp ht) hx.price hs hk hm hl ho hy hU hW hθ h
  rw [hm']
  exact raised hν ht hc hx G hs hk ho (fun a v x => dilation_translate S r.future a v x)
    hU hW (by rw [turned_sum]; exact S.clock_continues) hθ h hz hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
