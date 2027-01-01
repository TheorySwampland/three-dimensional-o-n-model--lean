module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Report
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shell and its aperture ratio are fixed before the angular
order. Only the permitted growth of the outer cutoff shrinks with
that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

variable {Y₀ : Shell ν A G} {N : ℝ}

variable {U : ℝ} {Y' : Shell ν A s.initial.g}

theorem effective (hk : Optics.Constants ν U) (hA : plain U+1 ≤ A) (hB : 13568 ≤ A)
    (hD : Offset.Delta Y' T) (hT : 1 ≤ T) (hp' : P ≤ 1)
    (h : Fine r s.initial.g Y'.μ e Y'.σ (exponent n ε))
    (hs : Model s Y' O n e ε C P D K N)
    (hu : s.Deep fun z => Run (s.frame r z.L z.R z.j) Y' r (s.size z)
      z.ν P e D (s.depth z.L z.R z.j)) :
    Effective s r O n P ε C K := by
  obtain ⟨ξ,hξ,L,hl⟩ := hu
  obtain ⟨η,hη,M,hm⟩ := deep_event s (stages h Y' U D T N)
  refine ⟨min ξ η,lt_min hξ hη,max L M,?_⟩
  intro z hz hn hv hs'
  exact report hk hA hB hD hT hp' h hs hs'
    (hm z hz ((le_max_right ..).trans hn) (hv.trans (min_le_right ..)))
    (hl z hz ((le_max_left ..).trans hn) (hv.trans (min_le_left ..)))

theorem uniform (hs : Stamped s) : Uniform s := by
  obtain ⟨U,hU⟩ := Optics.constants hν
  obtain ⟨A₀,h₀,h⟩ := hs
  let A := max A₀ (max (13568:ℝ) (plain U+1))
  have h₁ : A₀ ≤ A := le_max_left ..
  have h₂ : 13568 ≤ A := (le_max_left ..).trans (le_max_right ..)
  have h₃ : plain U+1 ≤ A := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨η,hη,hA⟩ := h A h₁
  obtain ⟨Y,_,hy⟩ := Frame.shell hν (zero_le_one.trans (h₀.trans h₁)) s.initial.g
    (by norm_num : (0:ℝ)<1/8) hη
  obtain ⟨ε,hε,C,hC,e₀,he₀,hY⟩ := hA Y hy
  obtain ⟨T,hT,hD⟩ := Offset.delta Y
  let e := min e₀ (1/100)
  have he : 0 < e := lt_min he₀ (by norm_num)
  have he' : e ≤ 1/100 := min_le_right ..
  obtain ⟨C₀,hC₀,hc⟩ := admits s.initial.g Y.fraction.1 Y.holder.1 ⟨he,he'⟩
  refine ⟨C₀,hC₀,ε,hε,C,hC,fun n => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := hc (exponent n ε) (exponent_ge n hε)
  obtain ⟨O,ho,hF,hO⟩ := hY e ⟨he,min_le_left ..⟩ n
  refine ⟨δ,hδ,O,ho,hF,?_⟩
  intro κ hκ r hr
  let P := min e (κ/4)
  have hp : P ∈ Ioc (0:ℝ) e := ⟨lt_min he (by positivity),min_le_left ..⟩
  have hm := hd r hr
  obtain ⟨D,hD',hu⟩ := run (Y' := Y) hm hp.1
  obtain ⟨K,hK,N,hs⟩ := hO P hp D hD'
  exact ⟨P,hp.1,by linarith only [show P ≤ κ/4 from min_le_right ..],
    K,hK,effective hU h₃ h₂ hD hT (hp.2.trans (by linarith only [he'])) hm hs hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
