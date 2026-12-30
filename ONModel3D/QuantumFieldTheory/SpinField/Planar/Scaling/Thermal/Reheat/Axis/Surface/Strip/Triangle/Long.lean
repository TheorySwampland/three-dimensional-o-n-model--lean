module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Angle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Angle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle

/-! Both rectangle orientations give the same uniform thermal rank estimate for a long column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle

open Filter StatisticalMechanics
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Pressure.Thermal.Triangle
open Planar.Recovery.Plane.Balance (reflected)
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Balance.Joint.Column (panel)
open Planar.Recovery.Plane.Balance.Heat.Board.Time (interval)
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

variable (β : Length.Band)

theorem panel_rect (n : ℕ) (p q b : ℕ+) :
    panel (interval (Strip.Column.Layer.layer β n p b) q.val) =
      Matrix.of fun i j =>
        rect p q (verticalWeight β b n) (link β b n) (leg β b n)
          (word n q b i).1 (word n q b i).2 (wire n p b j.1) (wire n p b j.2) := by
  apply Matrix.ext
  intro i j
  refine (interval_eq (face n b) (wire n p b) _ _ (stripe_eq β n p b) q.val i j.1 j.2).trans ?_
  exact actual_interval p q (verticalWeight β b n) (link β b n) (leg β b n) (leg_sum β b n) (word n q b i).1 (word n q b i).2
    (wire n p b j.1) (wire n p b j.2)

theorem stripe_norm (n : ℕ) (m b : ℕ+) :
    ‖reflected (stripe m (verticalWeight β b n) (link β b n) (leg β b n))‖ =
      ‖Strip.Flat.layer β n (2*m) b‖ :=
  (reflected_norm_eq (face n b) (wire n m b) _ _ (stripe_eq β n m b)).symm.trans
    (column_norm β n m b)

theorem vertical_nonneg (b : ℕ+) (n : ℕ) (q : Column b n) : 0 ≤ verticalWeight β b n q :=
  (Finset.prod_pos (fun _ _ => Real.exp_pos _)).le

theorem panel_width (n : ℕ) (m p b : ℕ+) (k : ℕ) (hp : p.val = 2*m.val+k) :
    mass (panel (interval (Strip.Column.Layer.layer β n p b) (m+m).val)) ≤
      ‖Strip.Flat.layer β n (2*m) b‖^k * (canonicalPartition β (graph m b) n Finset.univ)^2 := by
  rw [panel_rect,← stripe_norm β n m b,canonicalPartition_eq_board]
  exact Frame.width m (verticalWeight β b n) (link β b n) (leg β b n) (vertical_nonneg β b n) (leg_sum β b n) p k hp (word n (m+m) b)
    ((wire n p b).prodCongr (wire n p b))

theorem panel_height (n : ℕ) (m p b : ℕ+) (k : ℕ) (hp : p.val = 2*m.val+k) :
    mass (panel (interval (Strip.Column.Layer.layer β n (m+m) b) p.val)) ≤
      ‖Strip.Flat.layer β n (2*m) b‖^k * (canonicalPartition β (graph m b) n Finset.univ)^2 := by
  rw [panel_rect,← stripe_norm β n m b,canonicalPartition_eq_board]
  exact Frame.height m (verticalWeight β b n) (link β b n) (leg β b n)
    (vertical_nonneg β b n) (leg_sum β b n) p k hp (word n p b)
    ((wire n (m+m) b).prodCongr (wire n (m+m) b))

theorem rectangle :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (m t b : ℕ+),
        Even m.val → Even t.val →
        2*R.val ≤ m.val → m.val ≤ C*R.val →
        2*R.val ≤ t.val → t.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val →
      ∀ᶠ n in atTop, mass (panel (interval (Strip.Column.Layer.layer β n m b) t.val)) ≤
        Real.exp ((m.val:ℝ)*t.val*b.val*Strip.Flat.pressure β + K*b.val+ε*R.val) := by
  obtain ⟨K,hK,h⟩ := price
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h hC hε] with R hR β m t b hm ht hm₀ hm₁ ht₀ ht₁ hb₀ hb₁
  rcases le_total t.val m.val with hl | hl
  · obtain ⟨s,rfl⟩ := halve ht
    let k := m.val - (s+s).val
    change 2*R.val ≤ s.val+s.val at ht₀
    change s.val+s.val ≤ m.val at hl
    have hsm : m.val = 2*s.val+k := by
      change m.val = 2*s.val+(m.val-(s.val+s.val))
      omega
    have hs₀ : R ≤ s := by change R.val ≤ s.val; omega
    have hs₁ := (Nat.cast_le.mpr (show s.val ≤ m.val by omega)).trans hm₁
    have hk := (Nat.cast_le.mpr (show k ≤ m.val by omega)).trans hm₁
    filter_upwards [hR β s b k hs₀ hs₁ hb₀ hb₁ hk] with n hn
    refine (panel_width β n s m b k hsm).trans (hn.trans_eq ?_)
    rw [← hsm,show 2*s.val = (s+s).val from two_mul _,mul_comm ((s+s).val:ℝ)]
  obtain ⟨s,rfl⟩ := halve hm
  let k := t.val - (s+s).val
  change 2*R.val ≤ s.val+s.val at hm₀
  change s.val+s.val ≤ t.val at hl
  have hst : t.val = 2*s.val+k := by
    change t.val = 2*s.val+(t.val-(s.val+s.val))
    omega
  have hs₀ : R ≤ s := by change R.val ≤ s.val; omega
  have hs₁ := (Nat.cast_le.mpr (show s.val ≤ t.val by omega)).trans ht₁
  have hk := (Nat.cast_le.mpr (show k ≤ t.val by omega)).trans ht₁
  filter_upwards [hR β s b k hs₀ hs₁ hb₀ hb₁ hk] with n hn
  refine (panel_height β n s t b k hst).trans (hn.trans_eq ?_)
  rw [← hst,show 2*s.val = (s+s).val from two_mul _]

theorem rank (q : ℕ) (hq : 2 ≤ q) :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (m d b : ℕ+) (g : ℕ),
        Even m.val → Even d.val → Even (d.val-g-1) →
        2*R.val ≤ m.val → m.val ≤ C*R.val → 2*R.val ≤ d.val → d.val ≤ C*R.val →
        2*R.val ≤ d.val-g-1 → R ≤ b → b.val ≤ C*R.val →
        ∀ᶠ n in atTop,
          Column.Rank (Time.interval (Strip.Column.Layer.layer β n m b) (q*d.val-g))
            (Real.exp ((m.val : ℝ)*((q*d.val-g : ℕ) : ℝ)*b.val*Strip.Flat.pressure β+K*b.val+ε*R.val)) :=
  rank_of_rectangle rectangle q hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle
end
