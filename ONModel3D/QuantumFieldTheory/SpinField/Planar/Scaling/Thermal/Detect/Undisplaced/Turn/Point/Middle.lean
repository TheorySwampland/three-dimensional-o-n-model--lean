module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Point.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Cone.Word

/-! Words read from the middle layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Angular

section

variable {β : ℝ}

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Grid.Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open NonGaussian (betaChi)

variable {a c u v : Letter} {d : ℕ} {s L U : ℝ} {P : Frames ν R A} {p q : List Letter}

private theorem gap_half (h : Ahead t j γ η a c) (hg : 0 ≤ γ) (k : Fin 3) (s : ℝ) :
    Cone.Gap (γ/2) (η/2) (s * Complex.I) (((c.2 t - a.2 t : ℝ) : ℂ) / 2)
      (((c.2 j - a.2 j : ℝ) : ℂ) / 2) (((c.2 k - a.2 k : ℝ) : ℂ) / 2) := by
  apply vertical_gap
  · simp; linarith only [h.time]
  · simp
  · simp
  simp
  linarith only [h.time, h.gap hg]

private theorem gap_full (h : Ahead t j γ η a c) (hg : 0 ≤ γ) (k : Fin 3) (s : ℝ) :
    Cone.Gap (γ/2) (η/2) (s * Complex.I) (embed c.2 t - embed a.2 t)
      (embed c.2 j - embed a.2 j) (embed c.2 k - embed a.2 k) := by
  apply vertical_gap
  · simpa [embed] using sub_nonneg.mpr h.time.le
  · simp [embed]
  · simp [embed]
  simp only [embed, Complex.sub_re, Complex.ofReal_re]
  linarith only [h.time, h.gap hg]

theorem Frame.cost_clip (F : Frame ν R A t j) (hν : Row β ν)
    (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hb : |s| ≤ N^16) (hη : cutoff R ≤ η) (hu : η ≤ 1)
    (h₁ : Ahead t j (Shear.gamma N) η a u) (h₂ : Ahead t j (Shear.gamma N) η u v)
    (h₃ : Ahead t j (Shear.gamma N) η v c) :
    η^32 * ‖F.clip s a u v c‖ ≤ exp (482*N + 3*|s|) := by
  have hh := (Seam.coordinate_range hN hR hη hu).2 (s * Complex.I) (by
    simpa using (show |s| ≤ 4*N^16 by linarith only [hb, abs_nonneg s]))
  have hg := (margin_pos hN).le
  have hc : ‖F.clip s a u v c‖ ≤ Cone.leg A (Shear.gamma N/2) (η/2) s ^ 2 := by
    have he := (Cone.Magnetic.pair_le F.magnetic)
      hν hA hh u.1 v.1 (gap_half h₁ hg F.third s)
        (gap_full h₂ hg F.third s) (gap_half h₃ hg F.third s)
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_one, mul_zero, add_zero] at he
    exact he
  have he := (cutoff_pos ((Real.exp_pos _).trans_le hR)).trans_le hη
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ η^32)).trans
    ((leg_power hN hA ha he hu s 2).trans_eq (by push_cast; congr 1; ring))

private theorem step_long (hν : Row β ν)
    (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hd : 2 ≤ d) (hn : (d:ℝ) ≤ N) (h : t ≠ j)
    (hs : |s| = b) (hb : b ≤ N^16) (hη : cutoff R ≤ η) (hu : η ≤ 1)
    (hl : Cost (signal P) N (d-1) b L)
    (hm : p.length = 2*d) (hp : Ordered t j (Shear.gamma N) η p) :
    Angular.weight d η * ‖(P t j h).reading s p‖ ≤ exp (L + 3*b + 10000*N^2) := by
  obtain ⟨r, a, u, v, c, q, rfl, hr, hq⟩ :=
    split_four (p := p) (m := d-2) (n := d-2) (by omega)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := order_four hp
  have hd₁ : ((d-1 : ℕ):ℝ) ≤ N := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn
  have he := (cutoff_pos ((Real.exp_pos _).trans_le hR)).trans_le hη
  have hg := (margin_pos hN).le
  have h₆ := hl.left hN hd₁ h hs he hu (by omega) h₁ (h₂.gap hg)
  have h₇ := hl.right hN hd₁ h hs he hu (by omega) h₅ (h₄.gap hg)
  have h₈ := (Frame.cost_clip (P t j h)) hν hN hR hA ha (hs.trans_le hb) hη hu h₂ h₃ h₄
  rw [Angular.weight]
  refine (mul_le_mul_of_nonneg_left ((P t j h).norm_step s r q a u v c)
    (by positivity : 0 ≤ η^(32*d))).trans ?_
  rw [show 32*d = 16*(d-1)+(32+16*(d-1)) by omega, pow_add, pow_add, mul_mul_mul_comm,
    mul_mul_mul_comm (η^32)]
  refine (mul_le_mul h₆ (mul_le_mul h₈ h₇ (by positivity) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hs]
  have hn' : 1 ≤ N := by linarith only [hN]
  linarith only [le_self_pow₀ hn' (by decide : (2:ℕ) ≠ 0), sq_nonneg N]

theorem step (P : Frames ν R A) (hν : Row β ν)
    (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hd : 1 ≤ d) (hn : (d:ℝ) ≤ N) (hb : b ∈ Icc 0 (N^16)) (hL : 0 ≤ L)
    (hl : Cost (signal P) N (d-1) b L) :
    Cost (signal P) N d b (L+3*b+10000*N^2) := by
  intro t j l x s η hs hx
  rcases eq_or_lt_of_le hd with h | h
  · subst d
    refine (signal_le P hν hN hR hA ha (hs.trans_le hb.2) l hx).trans
      (Real.exp_le_exp.mpr ?_)
    push_cast
    rw [hs]
    have hn' : 1 ≤ N := by linarith only [hN]
    linarith only [hL, le_self_pow₀ hn' (by decide : (2:ℕ) ≠ 0), sq_nonneg N]
  rcases le_total η (2 * cutoff R) with ht | ht
  · exact (thin_signal P hν hN hR (hs.trans_le hb.2) l hx ht).trans
      (Real.one_le_exp_iff.mpr (by have := hb.1; positivity))
  have he := (cutoff_pos ((Real.exp_pos _).trans_le hR))
  rw [norm_weighted P hx.axis l x s hx.pos]
  exact step_long hν hN hR hA ha h hn hx.axis hs hb.2
    (by linarith only [ht,he]) hx.unit hl (length_ordered t l x)
      (ordered_of_gap hx.gap hx.regular (margin_pos hN) hx.pos l)

theorem reflection (P : Frames ν R A) (hν : Row β ν)
    (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N) :
    Reflection (signal P) N 10000 := by
  constructor
  · intro s hs t j l x b η hb hx
    simpa only [Nat.mul_zero, Nat.cast_zero, zero_mul] using
      signal_le P hν hN hR hA ha (hb.trans_le hs.2) l hx
  · intro d hd t j l x b η hb hx
    refine (signal_le P hν hN hR hA ha (hb.trans_le (by positivity)) l hx).trans
      (Real.exp_le_exp.mpr ?_)
    rw [hb]
    push_cast
    have h := hA.trans_le ha
    linarith only [mul_le_mul_of_nonneg_right hd h.le, sq_nonneg N]
  · intro d hd hn b _ L U hL _ hl hu
    exact middle P hN hd hn hL hl hu
  intro d hd hn b hb L hL hl
  exact step P hν hN hR hA ha hd hn hb hL hl

end

section

variable {β : ℝ}

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Grid.Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open NonGaussian (betaChi)
open Critical (spinMoment)
open MeasureTheory

namespace Frame
open Stress.Fixed.Construction.Mesh.Rotation.Angular.Frame

variable (P : Frame ν R A t j) {ι : Type*}

theorem raw_sample (hν : Row β ν)
    (l : Fin n → Fin 2) (v : Fin n → Site) (e : Equiv.Perm (Fin n))
    (hs : ∀ i k : Fin n, i < k → v (e i) t < v (e k) t) :
    ⟪P.L.vac, chain (P.insert ∘ l) (fun a c => P.L.step (v c - v a))
        (List.ofFn e) P.L.vac⟫_ℂ =
      ((magneticUnit ν R ^ n * Critical.spinMoment ν l v : ℝ) : ℂ) := by
  let xs := (List.ofFn e).map fun i => (l i, v i)
  have hx : xs.Pairwise fun a c => a.2 t < c.2 t := by
    rw [List.pairwise_map, List.pairwise_ofFn]
    exact fun i k hi => hs i k hi
  have he (σ : SpinConfiguration 2) :
      Spectrum.evaluate xs σ = ∏ i, (σ (v i)).val (l i) := by
    rw [Spectrum.evaluate, List.map_map, List.map_ofFn, List.prod_ofFn]
    exact Equiv.prod_comp e (fun i => (σ (v i)).val (l i))
  rw [raw_chain, List.length_ofFn, smul_apply, inner_smul_right,
    Complex.ofReal_mul, Complex.ofReal_pow]
  exact congrArg (_ * ·) (((Spectrum.Layer.word_moment P.L) hν xs hx).trans (by simp only [he, Critical.spinMoment]))

theorem lattice_error (hν : Row β ν)
    (hr : Cone.Range 3 R γ η 0) (l : Fin n → Fin 2) (v : Fin n → Site)
    (e : Equiv.Perm (Fin n)) {u : ℝ} (hu : 0 < u)
    (ht : ∀ i k : Fin n, i < k → u ≤ (v (e k) t : ℝ) - v (e i) t) :
    ‖P.sample l (lattice R ∘ v) 0 (List.ofFn e) -
      ((magneticUnit ν R ^ n * Critical.spinMoment ν l v : ℝ) : ℂ)‖ ≤
        (n : ℝ) * magneticUnit ν R ^ n * exp (-u * R^(-(1/4:ℝ))) := by
  have hs (i k : Fin n) (hi : i < k) : v (e i) t < v (e k) t :=
    Int.cast_lt.mp (sub_pos.mp (hu.trans_le (ht i k hi)))
  rw [← (Frame.raw_sample P) hν l v e hs, Frame.sample, ← inner_sub_right,
    ← sub_apply]
  refine (P.vac_le _).trans ?_
  have hh := chain_error (A := P.insert ∘ l) (p := List.ofFn e)
    (T := fun i k => P.link 0 (lattice R (v i)) (lattice R (v k)))
    (S := fun i k => P.L.step (v k - v i)) (magneticUnit_nonneg ν hr.hR.le)
    (Real.exp_pos (-u * R^(-(1/4:ℝ)))).le (fun i _ => P.insert_le hr.hR.le _)
    (List.pairwise_ofFn.mpr fun i k hi => P.lattice_norm hr (hs i k hi))
    (List.pairwise_ofFn.mpr fun _ _ _ => P.step_le _) (List.pairwise_ofFn.mpr (by
      intro i k hi
      rw [norm_sub_rev, lattice_link]
      have he := P.cut.error (v (e k) - v (e i)) (sub_nonneg.mpr (hs i k hi).le)
      refine he.trans (Real.exp_le_exp.mpr ?_)
      rw [Pi.sub_apply, Int.cast_sub]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (ht i k hi)) (by have := hr.hR; positivity)))
  rw [List.length_ofFn] at hh
  exact hh

end Frame

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular
end
