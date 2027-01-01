module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Rough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine a sharp real estimate and the higher-order bound on the
same physical visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped ContDiff

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Balance

variable {s : Scene hν hS hp} {r : Rates}
    {δ θ A B : ℝ}

theorem mixed (hw : WeightedAt s) (hr : Rough s) : MixedAt s := by
  obtain ⟨C₀,hC₀,ε,hε,C,hC,hw⟩ := hw
  obtain ⟨P,hP,hr⟩ := hr
  let ε' := min ε 1
  have he : ε' ∈ Ioc (0:ℝ) 1 := ⟨lt_min hε one_pos,min_le_right ..⟩
  obtain ⟨t,k,hk⟩ := choose hC he hP
  obtain ⟨C₁,hC₁,Y,hY,hh⟩ := hr k hk.width
  obtain ⟨A,hA,h⟩ := Polar.estimate (E := Point 2) hk.width
  let Q := max (C+P) Y
  refine ⟨max C₀ C₁,hC₀.trans (le_max_left ..),ε'/2,half_pos he.1,
    Q,hY.trans (le_max_right ..),k+1,?_⟩
  intro D hD m
  obtain ⟨δ,hδ,U,hu,hU,h₁⟩ := hw (7*m)
  obtain ⟨θ,hθ,V,hv,hV,h₂⟩ := hh D hD
  refine ⟨min δ θ,⟨lt_min hδ.1 hθ.1,(min_le_left ..).trans hδ.2⟩,
    U ∩ V,hu.inter hv,Set.subset_inter hU hV,?_⟩
  intro κ hκ r hs
  obtain ⟨K,hK,N,ξ,hξ,he₁⟩ := h₁ κ hκ r (relax hs (min_le_left ..) (le_max_left ..))
  obtain ⟨H,hH,T,ζ,hζ,he₂⟩ := h₂ κ hκ r (relax hs (min_le_right ..) (le_max_right ..))
  have ho : 1 ≤ 2*A*(K+H) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two hA) (by linarith only [hK,hH])
  refine ⟨_,ho,max N T,min ξ ζ,lt_min hξ hζ,?_⟩
  intro z hz hz' hn hν' M F w B ρ L c x hd Ω g hΩ hΩ' hy hg J hJ i j hj v hv
  obtain ⟨hf,hd'⟩ := he₂ z hz (fun y h => (hz' y h).2)
    ((le_max_right ..).trans hn) (hν'.trans (min_le_right ..))
    B ρ L c x hd Ω g hΩ hΩ' hy hg J hJ i
  refine final_price hk h hA hd.positive hK hH hY hd.unit hd.size
    (le_max_left ..) (le_max_right ..) hf ?_ hd' hj v hv
  intro y he'
  exact narrow hd.positive hd.unit.1 hK hd.size hC (min_le_left ..)
    (he₁ z hz (fun y h => (hz' y h).1) ((le_max_left ..).trans hn)
      (hν'.trans (min_le_left ..)) B ρ L c x hd (Ω y) g (hΩ' y he') hg J hJ i)

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
