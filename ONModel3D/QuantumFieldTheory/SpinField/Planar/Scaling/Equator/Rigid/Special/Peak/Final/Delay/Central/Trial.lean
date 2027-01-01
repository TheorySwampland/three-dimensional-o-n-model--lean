module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Strip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix one common annulus for the two physical sources and their compact
truncations. Its separation ratio is independent of the point position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

open Source.Expansion (Leg Posted measured Segment)
variable {h₀ : ℝ}

open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
variable {W y : ℝ} {p₀ : Point 2}
variable {β : ℝ}

structure Trial (F : Frame) (w : Window) (G : Rig F.ν) (a q t b d : ℝ) (x : Point 2)
    (σ L N K : ℝ) : Prop extends Pair F w G a q t b d x where
  cost : Tariff G K
  strip : Strip K σ L
  aperture : Degree G.V.σ N
  leftMargin : w.u ≤ σ^N
  rightMargin : F.ρ ≤ (σ^N)^3
  width : 4 * radius σ L ≤ w.f
  pointBound : ‖x‖ ≤ L
  sizeBound : a ≤ K
  barrier : ∀ v ∈ Icc (0:ℝ) 1, ∀ τ ≥ (0:ℝ), τ*(reach σ*(8*L))^2 ≤ 1 →
    ∃ β, Placement F (8*L) (reach σ) β K 4096 (profile F (radius σ L) v τ)

def outerFee (K : ℝ) := K*((K+2)*K^2)

namespace Trial

variable (h : Trial F w G a q t b d x σ L N K)
include h

theorem position : ‖F.position (siteAt F x)‖+1 ≤ 8*L := by
  have ht := h.offset x
  rw [norm_sub_rev] at ht
  have hp := h.prepared
  linarith only [norm_le_norm_sub_add (F.position (siteAt F x)) x,ht,
    h.pointBound,h.strip.length,hp.room,hp.radius,hp.small]

theorem restrict {τ : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hs : τ ∈ Icc (0:ℝ) 1)
    (he : τ*(reach σ*(8*L))^2 ≤ 1) :
    |reading F w a x (Single.field F w v τ 0) -
      reading F w a x (profile F (radius σ L) v τ)| ≤
        outerFee K * decay σ L * b^(-(4:ℝ)) := by
  have hp := h.pos
  have hK := h.cost.pos
  have hσ := h.strip.curvature.1
  have hL := zero_lt_one.trans_le h.strip.length
  obtain ⟨β,hb⟩ := h.barrier v hv τ hs.1 he
  have hf := profile_local G h.strip.wide hv hs
  have hg : Local G (Single.field F w v τ 0) := by
    rw [field_eq]
    exact profile_local G h.outer hv hs
  obtain ⟨hl,hi⟩ := reduced (F := F) (v := v) (σ := τ)
    (zero_lt_one.trans_le h.strip.wide) h.width
  have hx := h.exterior h.cost hf hg hl (reach_large h.strip.curvature)
    (by linarith only [h.strip.length] : 1 ≤ 8*L) h.position hi hb
  have hm := (reach_tail h.strip.curvature).trans h.strip.small
  have hh := mul_le_mul_of_nonneg_left hm (by unfold outerFee; positivity : 0 ≤ outerFee K)
  refine hx.trans (mul_le_mul ?_
    (rpow_le_rpow_of_exponent_ge hp h.inside (by norm_num)) (by positivity)
    (by unfold decay outerFee; positivity))
  refine le_trans (le_of_eq ?_) hh
  unfold outerFee
  ring

theorem small_wall (v : ℝ) (τ : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (hs : τ ∈ Icc (0:ℝ) 1) :
    |reading F w a x (Single.field F w v τ 0)| ≤ K^3*b^(-(4:ℝ)) := by
  have hK := h.cost.pos
  rw [field_eq]
  exact (h.bound h.cost (profile_local G h.outer hv hs)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge h.pos h.inside (by norm_num))
      (by positivity))

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
