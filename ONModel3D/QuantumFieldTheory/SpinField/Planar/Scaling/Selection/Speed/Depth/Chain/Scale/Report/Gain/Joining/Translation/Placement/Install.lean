module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Cell

/-! Use the Euclidean sensor in the central box and the transported law on each outer cell. All private draws are still conditional on the same field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

def margin (m : ℕ) := radius (m/16)

abbrev Outer (μ : FieldLaw 2) (U : Reader A) (m N : ℕ) (Z : Finset Site) :=
  ∀ i ∈ Z, i ∉ box N → Cell μ U (Recovery.Smooth.Exterior.outside (margin m))

def install (d : Outer μ U m N Z) : Sensor (Field 2) A where
  read ω i := if h : i ∈ Z ∧ i ∉ box N then (d i h.1 h.2).reader.law ω else U.sensor.read ω i
  measurable i a := by
    by_cases h : i ∈ Z ∧ i ∉ box N
    · simp only [dite_eq_left h]
      exact (d i h.1 h.2).reader.measurable a
    simp only [dite_eq_right h]
    exact U.sensor.measurable i a

theorem central (d : Outer μ U m N Z) (hi : i ∈ box N) (ω : Field 2) :
    (install d).read ω i = U.sensor.read ω i :=
  dite_eq_right (fun h => h.2 hi)

theorem external (d : Outer μ U m N Z) (hi : i ∈ Z) (hx : i ∉ box N) (ω : Field 2) :
    (install d).read ω i = (d i hi hx).reader.law ω :=
  dite_eq_left ⟨hi,hx⟩

theorem accessible (hu : Tight U) (d : Outer μ U m N Z) (hi : i ∈ Z)
    {n : ℕ} (hn : n ≤ m/16) (hx : i ∉ window n) (a : A) :
    Measurable[information (Recovery.Smooth.Exterior.outside (radius n))]
      (fun ω => ((install d).read ω i).mass a) := by
  by_cases he : i ∈ box N
  · simp only [central d he]
    refine (hu.read i a).mono (information_mono ?_) le_rfl
    have ho : (↑({i} : Finset Site) : Set Site) ⊆ (box (radius n) : Set Site)ᶜ := by
      rw [Finset.coe_singleton,Set.singleton_subset_iff]
      exact hx
    exact (Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1)).trans
      ((Set.subset_iUnion₂_of_subset i (Finset.mem_singleton_self i) Set.Subset.rfl).trans
        (Ball.cells_outer ho))
  simp only [external d hi he]
  have hr : radius n ≤ margin m := Nat.pow_le_pow_right (by decide) hn
  exact ((d i hi he).local_read a).mono
    (information_mono fun _ h => le_trans (Nat.cast_le.mpr hr : (radius n:ℝ) ≤ margin m) h) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
