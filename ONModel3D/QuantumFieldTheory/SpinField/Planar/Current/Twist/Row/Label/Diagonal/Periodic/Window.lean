module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Periodic.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Region

/-! A single eventual periodic comparison for all translated pairs
and triples at the prescribed scale. The double mark is kept fixed
when translating the two ordinary endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Torus

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter StatisticalMechanics NonGaussian
open PhaseDiagram.Threshold (Side Cube)
open Region (graph place place_add)
open Arrival (four)
open Jump (tile mem_tile)

variable {P : Side} {t : ℕ} {z u v i : Site}

theorem recenter (o : Cube P) (z u : Site) :
    place (place o z) (u-z) = place o u := by
  rw [← place_add, sub_add_cancel]

theorem upper (t : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ), q ≤ 1 →
      (∀ u ∈ tile (2*t) z, ∀ v ∈ tile (2*t) z,
        response (Region.graph P) q (place o u) (place o v) ≤
          2 * spinTwoPoint (XY.freeState betaChi) (v-u)) ∧
      ∀ i ∈ tile t z, ∀ u ∈ tile (2*t) z, ∀ v ∈ tile (2*t) z,
        fourPoint (XY.freeState betaChi) i i v u ≤ C →
          four (Region.graph P) (place o u) (place o v) (place o i) (place o i) q ≤ 2*C := by
  have hf : ∀ᶠ P : Side in atTop, ∀ i ∈ box (3*t), ∀ u ∈ box (3*(2*t)),
      ∀ v ∈ box (3*(2*t)), fourPoint (XY.freeState betaChi) i i v u ≤ C →
      ∀ o : Cube P, ∀ q : Cube P → ℝ, q ≤ 1 →
        four (Region.graph P) (place o u) (place o v) (place o i) (place o i) q ≤ 2*C := by
    refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun u _ =>
      (eventually_all_finset _).mpr fun v _ => ?_
    by_cases h : fourPoint (XY.freeState betaChi) i i v u ≤ C
    · exact (Label.Periodic.eventual_four u v i h hC).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [Region.eventual_full (2*t),hf] with P hp hh o z q hq
  constructor
  · intro u hu v hv
    have h := hp (place o z) q hq _ (mem_tile.mp hu) _ (mem_tile.mp hv)
    rwa [recenter, recenter, sub_sub_sub_cancel_right] at h
  intro i hi u hu v hv h
  have ha := Return.Active.band Label.critical
  have he : fourPoint (XY.freeState betaChi) (i-z) (i-z) (v-z) (u-z) =
      fourPoint (XY.freeState betaChi) i i v u := by
    change fourPoint (XY.freeState (Label.critical:ℝ)) _ _ _ _ =
      fourPoint (XY.freeState (Label.critical:ℝ)) _ _ _ _
    rw [Return.Label.center ha (i-z), sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right, Return.Label.center ha i]
  have ht := hh _ (mem_tile.mp hi) _ (mem_tile.mp hu) _ (mem_tile.mp hv)
    (he.trans_le h) (place o z) q hq
  rwa [recenter, recenter, recenter] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Torus
end
