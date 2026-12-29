module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Compact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Concentric double cones of a vacuum with a dilation. A far translation
in space carries a disk into the commutant of another one. The radial
contraction is compact once two nested disks split and once positive heat
brings all states close to the vacuum on small disks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
  (Space Speed core)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Geometry.Wedge UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}

/-- A fixed box of translations makes two disks spacelike. -/
theorem carries (S : Space G T R) (r s : ℝ) :
    ∃ d q : ℝ, 0 < d ∧ 0 < q ∧ Carries S.tube G.vacuum (disk G r) (disk G s).commutant d q := by
  let B := |r| + |s| + 1
  have hB : 0 < B := by positivity
  let Q (a : Point) : Prop := |a.1| < 1 ∧ |a.2.2| < 1 ∧ |a.2.1 - (2 * B + 1)| < 1
  have ho : ∀ᶠ a in 𝓝 ((0, 2 * B + 1, 0) : Point), Q a := by
    have h₁ : IsOpen {a : Point | |a.1| < 1} := isOpen_lt (by fun_prop) continuous_const
    have h₂ : IsOpen {a : Point | |a.2.2| < 1} := isOpen_lt (by fun_prop) continuous_const
    have h₃ : IsOpen {a : Point | |a.2.1 - (2 * B + 1)| < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact (h₁.inter (h₂.inter h₃)).mem_nhds (by simp)
  obtain ⟨a, b, c, d, hd, hbox⟩ := Axis.Dilation.Axes.box ho
  have hq (x : ℝ) (hx : |x| ≤ |a| + |b| + |c|) : ∃ I : Interval (2 * d) (|a| + |b| + |c| + d + 1),
      ∀ y ∈ Set.Ioo I.left I.right, |y - x| < d := by
    refine ⟨⟨x - d, x + d, by linarith, ?_, ?_⟩, fun y hy => ?_⟩
    · have := abs_sub x d
      rw [abs_of_pos hd] at this
      linarith
    · have := abs_add_le x d
      rw [abs_of_pos hd] at this
      linarith
    · rw [abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨I, hI⟩ := hq a (by linarith [abs_nonneg b, abs_nonneg c])
  obtain ⟨J, hJ⟩ := hq b (by linarith [abs_nonneg a, abs_nonneg c])
  obtain ⟨K, hK⟩ := hq c (by linarith [abs_nonneg a, abs_nonneg b])
  refine ⟨2 * d, _, by positivity, by positivity, I, J, K, fun x hx y hy z hz X hX => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hbox x y z (hI x hx) (hJ y hy) (hK z hz)
  set p := Axis.Dilation.Axes.point x y z
  refine ⟨T.act p X, ?_, ?_, ?_⟩
  · have hm : T.act p X ∈ G.net.alg ((fun q => q + p) '' core r) := by
      rw [← S.covariant]
      have hs : shifted p ((fun q => q + p) '' core r) = core r := by
        ext q
        simp [shifted]
      rwa [hs]
    refine G.locality (core s) _ (Axis.Dilation.core_open s)
      ((Homeomorph.addRight p).isOpenMap _ (Axis.Dilation.core_open r)) ?_ hm
    rintro u hu _ ⟨v, hv, rfl⟩
    obtain ⟨u₁, u₂, u₃⟩ := Axis.Dilation.core_bound hu
    obtain ⟨v₁, v₂, v₃⟩ := Axis.Dilation.core_bound hv
    change 0 < (u.1 - (v.1 + p.1)) * (u.2.2 - (v.2.2 + p.2.2)) + (u.2.1 - (v.2.1 + p.2.1)) ^ 2
    have hs := le_abs_self s
    have hr := le_abs_self r
    rw [abs_lt] at u₁ u₂ u₃ v₁ v₂ v₃ h₁ h₂ h₃
    have e₁ : |u.1 - (v.1 + p.1)| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
    have e₂ : |u.2.2 - (v.2.2 + p.2.2)| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
    have e₃ : B < -(u.2.1 - (v.2.1 + p.2.1)) := by linarith
    have e₄ : |(u.1 - (v.1 + p.1)) * (u.2.2 - (v.2.2 + p.2.2))| ≤ B * B := by
      rw [abs_mul]
      exact mul_le_mul e₁ e₂ (abs_nonneg _) hB.le
    have e₅ := mul_self_lt_mul_self hB.le e₃
    have := neg_abs_le ((u.1 - (v.1 + p.1)) * (u.2.2 - (v.2.2 + p.2.2)))
    nlinarith
  · refine (T.act p X).opNorm_le_bound (norm_nonneg _) fun w => ?_
    change ‖T.op p (X (T.op (-p) w))‖ ≤ _
    rw [(T.iso p).norm_map_of_map_zero (map_zero _)]
    exact (X.le_opNorm _).trans_eq (by rw [(T.iso (-p)).norm_map_of_map_zero (map_zero _)])
  · refine (S.axes_real x y z _).trans ?_
    change T.op p (X G.vacuum) = T.op p (X (T.op (-p) G.vacuum))
    rw [S.fixed]

/-- The remaining local facts about nested disks. -/
structure Nested (S : Space G T R) : Prop where
  unit : ‖G.vacuum‖ = 1
  split : ∀ r s, 0 < r → r < s → ∃ e : E ≃ₗᵢ[ℂ] Product E,
    ∀ X ∈ disk G r, ∀ Y ∈ (disk G s).commutant, ∀ x, e (X (Y x)) = rep X Y (e x)
  fade : ∀ η > (0:ℝ), ∃ r, 0 < r ∧ ∀ X ∈ disk G r, ∀ x y,
    ‖⟪heat S.clock 1 x, X (heat S.clock 1 y)⟫_ℂ -
      ⟪G.vacuum, X G.vacuum⟫_ℂ * ⟪heat S.clock 1 x, heat S.clock 1 y⟫_ℂ‖ ≤ η * ‖X‖ * ‖x‖ * ‖y‖

theorem disks (h : Speed G T) (S : Space G T R) (N : Nested S) :
    Disks S.tube G.vacuum (inversion h) (scaling h) (heat S.clock) (disk G) where
  unit := N.unit
  vacuum t := unitary_vacuum h.future.1 h.future.2 t
  heat _ _ := rfl
  dilate t r _ := disk_dilate h S t r
  mirror := conjugation_image (disk_standard h one_pos).1 (disk_standard h one_pos).2
  cyclic _ hr := (disk_standard h hr).1
  split := N.split
  carry r _ := ⟨r + 1, lt_add_one r, carries S r (r + 1)⟩
  fade := N.fade

/-- The radial contraction of the vacuum is a compact operator. -/
theorem radial_compact (h : Speed G T) (S : Space G T R) (N : Nested S) {r : ℝ}
    (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    IsCompactOperator (radial (inversion h) (scaling h) (heat S.clock) r) :=
  (disks h S N).compact (heats h S) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
