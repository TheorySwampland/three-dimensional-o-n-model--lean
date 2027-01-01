module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the angular order is fixed, the external cutoff can grow
slowly enough to absorb the error of the second aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}


open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

def exponent (n : ℕ) (ε : ℝ) := 20 + (n:ℝ) + ε

theorem exponent_ge (n : ℕ) (he : 0 < ε) : 1 ≤ exponent n ε := by
  unfold exponent
  linarith only [he,Nat.cast_nonneg (α := ℝ) n]

def reach (r : Rates) (M : ℝ) := exp (4*r.b₄*M)

def margin (r : Rates) (M : ℝ) := r.b_f*M/100

structure Fine (r : Rates) (G : Primitive.Control) (μ e σ Λ : ℝ)
    : Prop extends Setup r G μ e where
  unit : 1 ≤ Λ
  rate : 0 < σ
  small : e ≤ 1/100
  cost : 1 ≤ r.C
  outside : r.b₂ ≤ r.b₄
  room : (500+Λ)*r.b₄ ≤ r.b*σ/8

def Admits (G : Primitive.Control) (μ e σ C₀ : ℝ) :=
  ∀ Λ ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∀ r : Rates,
    Source.Room G δ C₀ r.b r.b₄ r.b₂ r.b_f r.b_h r.b_x r.C → Fine r G μ e σ Λ

theorem admits (G : Primitive.Control) (hm : 0 < μ) (hs : 0 < σ) (he : e ∈ Ioc (0:ℝ) (1/100)) :
    ∃ C₀ ≥ (1:ℝ), Admits G μ e σ C₀ := by
  obtain ⟨δ,hδ,C,hC,h⟩ := Moment.setup G hm he.1
  refine ⟨C,hC,fun Λ hΛ => ?_⟩
  have hh : 0 < 500+Λ := by linarith only [hΛ]
  let d := min δ (σ/8/(500+Λ))
  have hd : d ≤ δ := min_le_left ..
  have ht := hd.trans hδ.2
  refine ⟨d,⟨lt_min hδ.1 (by positivity),ht⟩,fun r hr => ?_⟩
  have hw : Setup r G μ e := h r
    ⟨⟨hr.exponent.1,hr.exponent.2.trans hd⟩,hr.width,
    ⟨hr.outer.1,hr.outer.2.trans (mul_le_mul_of_nonneg_right hd hr.exponent.1.le)⟩,
    ⟨hr.inner.1,hr.inner.2.trans (mul_le_mul_of_nonneg_right hd hr.outer.1.le)⟩,
    ⟨hr.field.1,hr.field.2.trans (mul_le_mul_of_nonneg_right hd hr.inner.1.le)⟩,
    ⟨hr.sensor.1,hr.sensor.2.trans (mul_le_mul_of_nonneg_right hd hr.field.1.le)⟩,
    ⟨hr.annulus.1,hr.annulus.2.trans (mul_le_mul_of_nonneg_right hd hr.sensor.1.le)⟩,
    hr.factor⟩
  refine ⟨hw,hΛ,hs,he.2,hC.trans hr.factor,hr.inner.2.trans
    (mul_le_of_le_one_left hr.outer.1.le ht),?_⟩
  have hv := (le_div_iff₀ hh).mp (show d ≤ σ/8/(500+Λ) from min_le_right ..)
  linarith only [mul_le_mul_of_nonneg_right hv hr.exponent.1.le,
    mul_le_mul_of_nonneg_left hr.outer.2 hh.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
