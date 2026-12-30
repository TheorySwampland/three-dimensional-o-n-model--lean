module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Catalog
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Pole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Gap
import Mathlib.Tactic.Linarith

/-! At every fixed angular mesh, one positive width works for
all ratios in the latitude patch. The symmetric slot width comes
from the open strip separating its two changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open Filter
open scoped Topology

structure Clear (n : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  small : 24*a ≤ 1
  pair : ∀ j : Pair n, ∀ κ ∈ Ioo (1:ℝ) 2, Cell.gap (left j κ) (right j κ) (16*a)
  quarter : ∀ κ ∈ Ioo (1:ℝ) 2, ∀ x ∈ north κ, ∀ y ∈ south κ, 16*a < dist x y

theorem Clear.gap (h : Clear n a) (hκ : κ ∈ Ioo (1:ℝ) 2) (i : Position n) :
    Cell.gap (start i κ) (finish i κ) (16*a) :=
  roll_gap _ (h.pair i.2 κ hκ)

theorem Clear.separate (h : Clear n a) (hκ : κ ∈ Ioo (1:ℝ) 2) (s : ℝ) :
    ∀ x ∈ roll s (north κ), ∀ y ∈ roll s (south κ), 16*a < dist x y :=
  fun _ hx _ hy => (h.quarter κ hκ _ hx _ hy).trans_eq
    ((rotation (Circle.exp (-s))).dist_map ..)

private theorem shape_gap {d : ℝ} {P : Prop} (hκ : κ ∈ Ioo (1:ℝ) 2)
    (h : Price.Shape (κ*Physical.thickness κ) (Physical.thickness κ) d P
      (E \ F) (E ∩ F) (F \ E)) (ha : a < d/24) : Cell.gap E F (16*a) := by
  intro x hx y hy
  have hu := h.start x ⟨hx.1,fun h => hx.2 (subset_closure h)⟩
  have hv := h.finish y ⟨hy.1,fun h => hy.2 (subset_closure h)⟩
  have he := (le_abs_self _).trans (Complex.abs_re_le_norm (x-y))
  rw [Complex.sub_re,← dist_eq_norm] at he
  linarith only [hu,hv,he,ha,mul_lt_mul_of_pos_left
    (Strong.thickness_bounds hκ).1 h.width.1]

private theorem below {b : ℝ} (hb : 0 < b) : ∀ᶠ a in 𝓝[>] (0:ℝ), a < b :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)

private theorem quarter_separation (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : a < 1/640) :
    ∀ x ∈ north κ, ∀ y ∈ south κ, 16*a < dist x y := by
  intro x hx y hy
  linarith only [(Strong.quarter_base hκ).far x hx y hy,ha]

private theorem eventually_gap (hn : 0 < n) (j : Pair n) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ κ ∈ Ioo (1:ℝ) 2, Cell.gap (left j κ) (right j κ) (16*a) := by
  rcases j with (b|k)
  · cases b
    · filter_upwards [below (show (0:ℝ) < 1/640 by norm_num)] with a ha κ hκ
      exact fun x hx y hy => quarter_separation hκ ha x hx.1 y hy.1
    filter_upwards [below (show (0:ℝ) < 1/8/24 by norm_num)] with a ha κ hκ
    have he := Physical.pole_shape (S := fun _ => 0) (fun _ _ => rfl) hκ
    exact shape_gap hκ he ha
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp k.property
  obtain ⟨d,hd,he⟩ := Physical.twin_shape hn hl (by omega)
  filter_upwards [below (show 0 < d/24 by linarith only [hd])] with a ha κ hκ
  exact shape_gap hκ (he hκ) ha

theorem eventually_clear (hn : 0 < n) : ∀ᶠ a in 𝓝[>] (0:ℝ), Clear n a := by
  have h := eventually_all.mpr (eventually_gap hn)
  filter_upwards [self_mem_nhdsWithin,below (show (0:ℝ) < 1/640 by norm_num),h] with a h₁ h₂ h₃
  exact ⟨h₁,by linarith only [h₂],h₃,fun _ hκ => quarter_separation hκ h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
