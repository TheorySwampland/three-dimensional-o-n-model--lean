module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Uniform

/-! The private letters read by the thick sensor are exterior to the resampled portion of the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Replace (relocate)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

open Reference Recovery.Letter
open Block (width center)
open Layout (Room diameter)
open Survey (span thickness)
open Equator.Rigid (axialUnit)

variable {A : Type} [Fintype A] {m j d L g N w : ℕ} {p y : Site}
    {K : Channel (width m) A} {S : Finset Site} {a : Signal.Mark}
    {ν : ProbabilityMeasure Ω} {ρ q : Spacing} {D : ℝ}

theorem exterior (P : Sensor A 0 L) (hK : Meet.Mixing.Interior K) (h : Room m j d)
    (e : Entry.support K (Layout.report m j d p) ⊆ S) :
    ∀ i, DependsOn ((Entry.sample K _ e).obs P i)
      (StatisticalMechanics.move (center 0 L p) (box (height L d)) : Set Site)ᶜ := by
  refine fun i => (Entry.report_uses hK e).obs P ?_ i
  intro z hz x hx he
  have hs := within h he
  rw [Block.mem_tile.mp hx] at hs
  exact hz hs

theorem fits (h : Layout.Aligned L d w p y) (hd : 320 ≤ d) :
    height L d + 10*width L ≤ w := by
  have hh := wide hd L
  have hm : 16 * height L d ≤ width L * d := by
    rw [height,← mul_assoc,mul_comm (width L) d]
    exact Nat.mul_le_mul_right _ (by omega)
  have hw := h.wall
  omega

set_option maxHeartbeats 800000 in
theorem observation (hν : IsFreeBoundaryState betaChi ν) (hD : 1 ≤ D)
    (hU : Uniform hν ρ D) (P : Sensor A 0 L) (hK : Meet.Mixing.Interior K)
    (hρ : ρ.val ≤ 1) (h : Layout.Placed m N j (diameter ρ a) a.1)
    (hy : Layout.Aligned L (diameter ρ a) w a.1 y)
    (hq : |q.val⁻¹ / width L - (a.2.1:ℝ)| ≤ 1)
    (hw : 4 * span m g (thickness 4 j) a L ≤ w)
    (e : Entry.support K (Layout.sensor m N ρ j a) ⊆ S) :
    let G := Thick.field hν m g j L a q y
    let Y := Entry.sample K (Layout.sensor m N ρ j a) e
    (∀ i, |Thick.forecast ν (Y.obs P) G i| ≤ D) ∧
    ∃ G' : Observable, Test G' D ∧
      predict w (G' ∘ StatisticalMechanics.shift (-y)) =
      predict w (G ∘ StatisticalMechanics.shift (-y)) := by
  intro G Y
  let b := span m g (thickness 4 j) a L
  let s := height L (diameter ρ a)
  let z := center 0 L a.1
  let X := (axialUnit hν q).val • Magnet.spinAt (y-z) a.2.2
  have hx : IsBoundedObservable X :=
    (IsBoundedObservable.of_continuous (Magnet.continuous_spinAt _ _)).smul _
  have hd := size h
  have hh : 20*width L ≤ s := wide hd L
  have hl := Block.width_pos L
  have hy' : y-z ∈ box (s/2) := by
    apply Critical.Cut.box_subset (by omega : 10*width L ≤ s/2)
    rw [mem_box_norm,← dist_eq_norm,dist_comm,Nat.cast_mul,Nat.cast_ofNat]
    exact hy.center_le
  obtain ⟨hr,hs⟩ := range hρ hd hq
  have ht : Test (predict s X) D := hU (by omega : 2 ≤ s) hy' hr hs a.2.2
  have ha := raised hx ht z b
  refine ⟨?_,_,ha,?_⟩
  · have he := same_report hν hx (Y.obs_test P) (exterior P hK h.room e) b
    change ∀ i, |Thick.forecast ν (Y.obs P) (relocate z (predict b X)) i| ≤ D
    rw [he]
    exact Thick.forecast_bound ν (Y.obs_test P) (Y.obs_nonneg P) ha (zero_lt_one.trans_le hD)
  have hz : z-y ∈ box (10*width L) := by
    rw [mem_box_norm,← dist_eq_norm,Nat.cast_mul,Nat.cast_ofNat]
    exact hy.center_le
  have hj := (Nat.le_mul_of_pos_right 25 (Block.width_pos m)).trans h.large
  have hm : 40 ≤ thickness 4 j :=
    (by decide : 40 ≤ 25^4).trans (Nat.pow_le_pow_left (hj.trans (le_max_right 1 j)) 4)
  have hb : 10*width L ≤ b := Layout.large_span m g hm a L
  change 4*b ≤ w at hw
  exact same_wall hx hz (by omega : 0 < b) (by omega) (fits hy hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation
end
