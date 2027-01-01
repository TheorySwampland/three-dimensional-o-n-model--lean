module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Size
import Mathlib.Tactic.Linarith

/-! Select the shared room between the annular, sensor and physical cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Peak Peak.Curvature
open Rigid.Special.WallFilter (Polar Reading)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {D d P : ℝ} {z : Sample}


open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)

variable {g : Primitive.Control} {M a q t B L C : ℝ}
    {F : Frame} {H : Shell F.ν D g}

def band (r : Rates) (M : ℝ) :=
  Window.shrink r.b₂ r.b r.b₄ r.b_f r.C M

def shifted (r : Rates) (M B : ℝ) :=
  adjusted (band r M) B (small r M B)

structure Setup (r : Rates) (g : Primitive.Control) (μ e : ℝ) : Prop where
  lower : 0 < r.b
  slow : 64*r.b ≤ g.c
  inner : 0 < r.b₂
  field : 0 < r.b_f
  narrow : 2*r.b₂ ≤ r.b
  fine : r.b_f ≤ r.b₂
  width : r.b_f ≤ r.b₄
  outer : 32*r.b₄ ≤ g.c
  far : 4*r.b₄ ≤ e
  edge : 0 < r.C
  aperture : 1 ≤ μ*r.C
  side : 1 ≤ e*r.C

variable {μ e : ℝ}

structure Late (r : Rates) (M B e : ℝ) : Prop where
  large : 10 ≤ r.b*M
  threshold : log r.C ≤ r.b₂*M/2
  inner : exp (-(r.b₂*M/2)) ≤ e
  band : 4 ≤ exp (r.b₄*M)
  size : 0 ≤ M
  positive : 0 < B
  shift : |log B| ≤ r.b_f*M/100

theorem Setup.late (h : Setup r g μ e) :
    ∀ᶠ M : ℝ in atTop, ∀ B > 0, |log B| ≤ r.b_f*M/100 → Late r M B e := by
  have h₁ : 0 < e := pos_of_mul_pos_left (zero_lt_one.trans_le h.side) h.edge.le
  have h₂ := h.field.trans_le h.width
  have ht : Tendsto (fun M : ℝ => r.b₂*M/2) atTop atTop :=
    (tendsto_id.const_mul_atTop h.inner).atTop_div_const (by norm_num)
  filter_upwards [(tendsto_id.const_mul_atTop h.lower).eventually_ge_atTop 10,
    ht.eventually_ge_atTop (log r.C),(tendsto_exp_neg_atTop_nhds_zero.comp ht).eventually_le_const h₁,
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h₂)).eventually_ge_atTop 4,
    eventually_ge_atTop 0] with M ha hb hc hd hm
  exact fun B hp hs => ⟨ha,hb,hc,hd,hm,hp,hs⟩

namespace Late

variable (h : Setup r g μ e) (w : Late r M B e)
include h w

theorem logs :
    0 ≤ r.b_f*M ∧ r.b_f*M ≤ r.b₂*M ∧ 2*r.b₂*M ≤ r.b*M ∧ r.b_f*M ≤ r.b₄*M :=
  ⟨mul_nonneg h.field.le w.size,mul_le_mul_of_nonneg_right h.fine w.size,
    mul_le_mul_of_nonneg_right h.narrow w.size,mul_le_mul_of_nonneg_right h.width w.size⟩

theorem sizes (ht : M ≤ t) (ha : exp (-(g.c/16*M)) ≤ a)
    (hq : q ∈ Icc 0 P) (ho : q ≤ 1) : Sizes g r M a q P t B := by
  obtain ⟨hi,hj,hk,_⟩ := logs h w
  exact ⟨w.positive,h.slow,ht,w.size,h.lower,w.large,
    by linarith only [hi,hj,hk,w.shift],ha,hq,ho⟩

theorem separation :
    small r M B ≤ (shifted r M B).v ∧
    (shifted r M B).v ≤ (shifted r M B).u := by
  obtain ⟨h₀,h₁,h₂,_⟩ := logs h w
  refine ⟨le_max_right ..,max_le ?_ ?_⟩
  · apply div_le_div_of_nonneg_right _ w.positive.le
    exact exp_le_exp.mpr (by linarith only [h₀,h₁,h₂])
  rw [← middle_div w.positive]
  apply div_le_div_of_nonneg_right _ w.positive.le
  exact exp_le_exp.mpr (by linarith only [h₀,h₁,h₂,(abs_le.mp w.shift).2])

end Late

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
