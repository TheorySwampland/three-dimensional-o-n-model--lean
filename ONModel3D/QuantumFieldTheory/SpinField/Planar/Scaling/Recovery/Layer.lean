module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Scale
import Mathlib.Tactic.Linarith

/-!
# Magnetic recovery from the inner boundary layer of a cube

Move the six faces inwards. One concentric gap then places the
whole noisy panel on the cube side of the original boundary. The
information loss is uniform over finite records outside the doubled
cube and over the tests subsequently applied to those records.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer

open Critical NonGaussian MeasureTheory StatisticalMechanics Filter
open Stress.Fixed.Construction.Displacement Scaling.Equator.Window
open Report.Layer (cmi)
open Report.White.Predict (choose_rate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}

/-- A fixed precision cap serves every sufficiently large radius.
The remote record can include sites on all sides of the cube. -/
def Interior (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Site,
    ∀ B : Finset Site, Disjoint B (move c (box (2*n))) →
    ∃ Y : Ramp.Panel, Y.Fits (move c (box (n-4))) M ∧
      cmi ν ∅ B (move c (box n)) ≤
        (panelCost ν (boxSum ν (2*(3*(4*n)))) Y B).toReal + ε

theorem ThreeStep.interior (hs : ThreeStep hν) : Interior ν := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := hs.budget
  obtain ⟨m,hm⟩ := exists_nat_gt (6 * (49^2 * C) / (ε/2))
  have hm' : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hlarge := ((div_lt_iff₀ (half_pos hε)).mp hm).le
  obtain ⟨δ,hδ,hu,hw⟩ := choose_width m
  obtain ⟨d,hd⟩ := hs
  let b := Ramp.White.enlarge d
  obtain ⟨M,hM,hp⟩ := choose_rate b δ (half_pos hε)
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp (hb.and hp)
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp hd
  refine ⟨M * (36^2 * slidingConstant),
    mul_pos hM (mul_pos (by norm_num) slidingConstant_pos), ?_⟩
  filter_upwards [hw, eventually_ge_atTop (3*r₀), eventually_ge_atTop (3*s₀)] with n hw' hn₀ hn₁
  intro c B hB
  obtain ⟨r,k,hr,hk,hkr,hthin,he,hfit⟩ := hw'
  obtain ⟨hcost,j,hj,hcap,hlim⟩ := hr₀ r (by omega)
  have hs' : Ramp.Step b (Ramp.White.table hν (boxSum ν (2*r))) c (2*r) ∅ :=
    Ramp.White.enlarge_step (hs₀ (2*r) (by omega) c ∅ (by decide))
  have hB' : Disjoint B (move c (box (4*r))) :=
    hB.mono_right (Finset.map_subset_map.mpr (Cut.box_subset (by omega)))
  let g := gap hδ hu hB'
  have hready : Ramp.Ready b (2*r) g.width (Ramp.ratio (2*r) j) := by
    rw [gap_width]
    exact hj
  obtain ⟨Y,hY,herr,_⟩ := hs'.panel hν (Ramp.White.point_bound hν (2*r) (le_max_right _ _))
    j g hready
  have hmain : cmi ν ∅ B (move c (box (2*r-1))) ≤
      (panelCost ν (boxSum ν (2*r)) Y B).toReal + ε/2 :=
    (reverse hν g hY.1 _).trans (add_le_add le_rfl (herr.trans hlim))
  have hface := move_increment hν hC hcost hk hkr hthin hB'
  rw [he] at hface
  have hdrop := le_of_mul_le_mul_left (hface.trans hlarge) hm'
  have hy : Y.Fits (move c (box (n-4))) M :=
    ⟨hY.1.trans ((gap_support hδ hu hB').trans
      (Finset.map_subset_map.mpr (Cut.box_subset (by omega)))), (Ramp.Panel.relax hY hcap).2⟩
  have hZ := Threshold.boxSum_pos hν (2*(3*(4*n)))
  refine ⟨_,rescale_fits hy (Threshold.boxSum_pos hν (2*r)) hZ
    (compare_sum hν hr (by omega)),?_⟩
  rw [rescale_cost ν hZ]
  linarith only [hmain,hdrop]

theorem Interior.shield (hs : Interior ν) : Shield ν := by
  intro ε hε
  obtain ⟨M,hM,h⟩ := hs ε hε
  refine ⟨M,hM,?_⟩
  filter_upwards [grows.eventually h,grows.eventually_ge_atTop 4] with a ha hn
  let n := radius a
  have hn' : 4 ≤ n := hn
  obtain ⟨Y,hY,hcost⟩ := ha (center n) (move (-center n) (box n)) (far (by omega))
  refine ⟨_,_,Y,cover a,mirror_cover a,(far (by omega)).symm,?_,?_,hcost⟩
  · exact (Finset.coe_subset.mpr hY.1).trans (interior a (by omega))
  · exact ⟨hY.1.trans (Finset.map_subset_map.mpr (Cut.box_subset (by omega))),hY.2⟩

theorem ThreeStep.shield (hs : ThreeStep hν) : Shield ν :=
  hs.interior.shield

/-- The same rectangular inputs used for exterior white prediction
also control prediction from inside the physical cube. -/
theorem shield (hν : IsFreeBoundaryState betaChi ν) (hs : NineStep hν) : Shield ν :=
  (threeStep hs).shield

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer
end
