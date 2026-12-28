module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Separate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Separate

/-! The mass estimate follows from the factorial bound at each mesh in
the tail. The reflected square uses the same state on its two sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage stage_le)
open Cloud (Pos Stage one table table_sample sample_mono sample_nonneg)
open Collision.Ring (Wall)
open NonGaussian.Harmonic.Spatial (point unit_zero)
open Replica.Free (Dose)
open Collision.Lower (mass sample_mass reflected_pos reflected_distance mass_product mirror_product)

variable {ν : Path} {z : UnitFn} {U : Tail} {δ : ℝ}

theorem mesh_tail (U : Tail) : Tendsto Prod.snd (stage U : Filter Stage) (U.val : Filter ℕ) :=
  (tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)

theorem mass_bound_on (h : SeparatedBound ν z U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in (U.val : Filter ℕ), ∀ P N : List Dose, Pos P → Pos N →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |(table (ν n) z n P N).re| ≤ (P.length.factorial : ℝ) * C^P.length *
        (P.map mass).prod * (N.map mass).prod := by
  obtain ⟨C,hC,hs⟩ := site_dist_bound_on h hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hs] with n hn P N hP hN hd
  rw [table_sample, abs_of_nonneg (sample_nonneg hP (fun p _ =>
    sample_nonneg hN (fun q _ => Active.site_nonneg (h.free n) z n p q))),
    mul_right_comm _ _ (N.map mass).prod, ← sample_mass P, ← sample_mass N]
  refine sample_mono hP fun p hp => sample_mono hN fun q hq => ?_
  rw [← hp.length_eq]
  refine hn p q fun i hi j hj => ?_
  obtain ⟨u,hu,hi'⟩ := hp.mem hi
  obtain ⟨v,hv,hj'⟩ := hq.mem hj
  exact hd u hu v hv i hi' j hj'

theorem separated_square_on (h : SeparatedBound ν z U) (hδ : 0 < δ) (w : Wall) (M : ℝ) (l : ℕ) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in (U.val : Filter ℕ), ∀ P N : List Dose, P.length + N.length = l → Pos P → Pos N →
      (∀ u ∈ P ++ N, mass u ≤ M ∧ ∀ i ∈ u.support, δ ≤ w.gap (point n i)) →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |one (ν n) z n w.axis (w.height n) P N P N| ≤ B := by
  obtain ⟨C,hC,hbound⟩ := mass_bound_on h hδ
  refine ⟨(l.factorial : ℝ) * C^l * |M|^l * |M|^l, ?_⟩
  filter_upwards [hbound, (unit_zero (tendsto_id.mono_left U.property)).eventually_le_const hδ]
    with n hb ht P N hl hp hn hm hs
  have he := reflected_distance (w := w) ht (fun u hu => (hm u hu).2) hs
  have hu := hb _ _ ((reflected_pos _ _ hn).append hp) ((reflected_pos _ _ hp).append hn) he
  have hm' := mass_product (hp.append hn) (fun u hu => (hm u hu).1)
  rw [List.length_append, hl] at hm'
  have hprod : ((N ++ P).map mass).prod = ((P ++ N).map mass).prod :=
    (List.perm_append_comm.map mass).prod_eq
  rw [List.length_append, List.length_map, Nat.add_comm, hl, mirror_product, mirror_product,
    hprod] at hu
  exact hu.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm'.2 (by positivity))
    hm'.2 hm'.1 (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
