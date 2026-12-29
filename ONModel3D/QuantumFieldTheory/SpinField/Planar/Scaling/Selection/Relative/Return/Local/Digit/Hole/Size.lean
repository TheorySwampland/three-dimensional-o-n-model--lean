module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Size.Extend

/-! On the full physical high-band kernel, the translated real
segment has exponentially decaying weighted moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Letter.Packet Letter.Packet.Field
open LocalTest (regular reverse)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

theorem shifted_size (hspace : ShiftedTail v) {T : ℝ} (hT : 3 ≤ T)
    (L k p : ℕ) (hp : 2 ≤ p) :
    ∃ l r : ℕ, p ≤ r ∧ ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (s : ℕ) (z : Site), FitsSegment m L s z →
      ∀ x : regular v.fixed, Band.readings v T x = 0 →
        Moment.size v.fixed k p (((reverse v.estimates)^s)
          (shiftMap v.fixed v.homogeneous z x)).val ≤
          C * (((width m:ℝ)^(-T))*ρ)^s * Moment.size v.fixed l r x.val := by
  obtain ⟨a,C,ρ,hC,hρ,hρ',h⟩ := localized_size v hspace hT L k p hp
  let c (s : ℕ) := C * ((width m:ℝ)^(-T)*ρ)^s
  have hc (s : ℕ) : 0 ≤ c s := by
    change 0 ≤ C * ((width m:ℝ)^(-T)*ρ)^s
    exact mul_nonneg hC
      (pow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hρ.le) _)
  have hG (s : ℕ) (z : Site) : Extends (segmentMap v s z) :=
    ⟨(step v.fixed ^ s).comp (Meet.Restart.Layer.translate v.homogeneous z),
      fun x => (segmentMap_val v s z x).symm⟩
  obtain ⟨l,r,hr,D,hD,hglobal⟩ := extend_local_size hp (c := c) hc hG
    (Band.readings_controlled v T) (fun s n z hz x hx hlocal => h s n z hz x hlocal hx)
  refine ⟨l,r,hr,C*D,ρ,mul_nonneg hC hD,hρ,hρ',fun s z hz x hx => ?_⟩
  change Moment.size v.fixed k p (segmentMap v s z x).val ≤ _
  exact (hglobal s z hz x hx).trans_eq (by dsimp only [c]; ring)

theorem common_size (hspace : ShiftedTail v) {T : ℝ} (hT : 3 ≤ T)
    (q k p : ℕ) (hp : 2 ≤ p) :
    ∃ l r : ℕ, p ≤ r ∧ ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (N : ℕ) (u : Fin q → Site), ∃ a ∈ box (radius m N),
        ∀ (i : Fin q) (start s : ℕ), start+s ≤ N → 2*q+2 ≤ s →
          let z := residue m s (ancestor m start (u i+a))
          ∀ x : regular v.fixed, Band.readings v T x = 0 →
            Moment.size v.fixed k p (((reverse v.estimates)^s)
              (shiftMap v.fixed v.homogeneous z x)).val ≤
              C * (((width m:ℝ)^(-T))*ρ)^s * Moment.size v.fixed l r x.val := by
  obtain ⟨l,r,hr,C,ρ,hC,hρ,hρ',h⟩ := shifted_size v hspace hT (2*q+2) k p hp
  have hm : 1 ≤ m := by
    have hw : 2 < (width m:ℝ) := v.wide
    by_contra! h'
    have hz : m = 0 := by omega
    norm_num [hz,width] at hw
  refine ⟨l,r,hr,C,ρ,hC,hρ,hρ',fun N u => ?_⟩
  obtain ⟨a,ha,hs⟩ := common_segment hm N u
  exact ⟨a,ha,fun i start s hN hL =>
    h s _ (hs i start s hN hL)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
