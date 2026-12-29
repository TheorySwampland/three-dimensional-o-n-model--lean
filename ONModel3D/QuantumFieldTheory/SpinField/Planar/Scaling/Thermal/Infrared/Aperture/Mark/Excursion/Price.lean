module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Price

/-! Remove a charged loop at an untouched exit cube, then average
the remaining endpoint over the outer samples on this row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}
variable (τ : Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open Current.Twist.Row.Aperture.Excursion (Room Shell Clean outside read_one hitting arm price price_mean mean factor)
open Scaling.Record.Contact (disk around around_mem around_card cube_upper clock)
open Clock (WeakHit)
open Critical (mem_box_norm)
open Threshold (axial)
open Qualification (amplitude)

variable {B U : ℕ} {K C : ℝ}

theorem loop (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale τ i j C) (hij : i ≤ j) (ht : WeakHit τ B K N i z)
    (hq : Linear.Clear q z (B * 2^i))
    (hx : (B:ℝ) * 2^i + 2^i < dist x.val z) :
    Arrival.visit G q x x (cube z (2^i)) ≤
      ENNReal.ofReal (K * 21^3 * C * amplitude ν (2^j)) := by
  have hr : around z (B * 2^i) ⊆ box N := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact hq.room _ hu
  have hy : around z (10 * 2^i) ⊆ box N := by
    intro v hv
    apply hr
    exact around_mem.mpr ((around_mem.mp hv).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hB)))
  let D := disk N z (B * (2:ℝ)^i)
  have hb : (10:ℝ) ≤ B := by exact_mod_cast hB
  have h₁ (u : ↥(box N)) (hu : u.val-z ∈ box (2^i)) : D u := by
    have h := mem_box_norm.mp hu
    rw [Nat.cast_pow,Nat.cast_two] at h
    change dist u.val z ≤ _
    rw [dist_eq_norm]
    exact h.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hb]))
  have h₂ (u : ↥(around z (10*2^i))) : D (Scaling.Record.Contact.embed hy u) := by
    have h := around_mem.mp u.property
    push_cast at h
    change dist u.val z ≤ _
    rw [dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have he (u : ↥(box N)) (hu : D u) : q u = 1 := by
    apply hq.intact
    rw [cube,mem_box_norm,← dist_eq_norm]
    push_cast
    exact hu
  have hx' : ¬ D x := not_le.mpr (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hx)
  have hsat := hitting G (ht hr hy) h₁ h₂ hq.nonneg hq.upper he hx' hx'
  have ha (u : ↥(around z (10*2^i))) : (2:ℝ)^i <
      dist x.val (Scaling.Record.Contact.embed hy u).val := by
    have hu : dist (Scaling.Record.Contact.embed hy u).val z ≤ (B:ℝ) * 2^i := h₂ u
    linarith only [hx,hu,dist_triangle x.val (Scaling.Record.Contact.embed hy u).val z]
  have hg := Clock.clock_pos τ i
  have had := (Length.Return.Active.band τ).amplitude_pos (2^j)
  have hC := hs.pos
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hg).ne' ENNReal.ofReal_ne_top).mp
  refine hsat.trans ?_
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul Finset.univ _ _
    (fun u _ => ENNReal.ofReal_le_ofReal (hs.charge hq.upper (ha u)))) _).trans ?_
  rw [Finset.card_univ,Fintype.card_coe,around_card,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul hK.le,← ENNReal.ofReal_mul hg.le]
  have hc : ((box (10*2^i)).card : ℝ) ≤ 21^3 * ((2:ℝ)^i)^3 := by
    have h := cube_upper 10 (t := 2^i) (one_le_pow₀ one_le_two)
    norm_num at h ⊢
    exact h
  have hw := (Length.Return.Active.band τ).amplitude_antitone (Nat.pow_le_pow_right (by decide : 0 < 2) hij)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [clock]
  calc
    _ ≤ K * (21^3 * ((2:ℝ)^i)^3 * (C * amplitude ν (2^j)^2)) := by gcongr
    _ = ((2:ℝ)^i)^3 * amplitude ν (2^j) * (K * 21^3 * C * amplitude ν (2^j)) := by ring
    _ ≤ _ := by gcongr

theorem closed (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale τ i j C) (hij : i ≤ j) (ht : ∀ z, WeakHit τ B K N i z)
    (hr : Room N o r) (hsize : 4*(2^i + (B+1)*2^i) ≤ r)
    (hU : 1 ≤ U) (hu : 2*r ≤ U*2^i)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : Clean q o r) (hx : dist x.val o ≤ 2^i) :
    Arrival.visit G q x x (outside o r) ≤
      ENNReal.ofReal ((U:ℝ)^3 * (K * 21^3 * C) * amplitude ν (2^j)) := by
  have hd : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hd' : 4*(2:ℝ)^i ≤ r := by exact_mod_cast (show 4*(2:ℕ)^i ≤ r by omega)
  have hp : 0 < (2:ℝ)^i := by positivity
  have hx' : ¬ outside o r x := not_le.mpr (by linarith only [hd',hp,hx])
  rw [← read_one,mul_assoc ((U:ℝ)^3),ENNReal.ofReal_mul (by positivity)]
  refine cover τ hq hx' hd (by omega) hU hu 1 fun z hz hl => ?_
  have h₁ : Shell o z r (2^i) ((B+1)*2^i) := ⟨hz,hl,hsize⟩
  have h₂ : Shell o z r (2^i) (B*2^i) := by
    refine ⟨hz,hl,?_⟩
    rw [Nat.add_mul] at hsize
    omega
  have hf := h₁.far (show 4 * dist x.val o ≤ r by linarith only [hd',hx]) (by omega)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_two,add_mul,one_mul] at hf
  rw [read_one]
  exact loop τ hB hK hs hij (ht z) (h₂.clear hq hq' hc hr) hf

theorem restore (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale τ i j C) (hij : i ≤ j) (ht : ∀ z, WeakHit τ B K N i z)
    (hr : Room N o r) (hsize : 4*(2^i + (B+1)*2^i) ≤ r)
    (hU : 1 ≤ U) (hu : 2*r ≤ U*2^i)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : Clean q o r) (hx : dist x.val o ≤ 2^i)
    (ha : 8*(r:ℝ) ≤ dist a.val o)
    {J : Type} (S : Finset J) (F : J → ↥(box N)) (hn : S.Nonempty)
    (hf : ∀ z ∈ S, 2*(r:ℝ) ≤ dist (F z).val o ∧ (2:ℝ)^i < dist (F z).val a.val) :
    price G q x a (outside o r) (mean G S F) ≤
      ENNReal.ofReal (factor U K C * axial ν (2^j) * amplitude ν (2^j)) := by
  have hloop := closed τ hB hK hs hij ht hr hsize hU hu hq hq' hc hx
  have hd : 4*(2:ℝ)^i ≤ r := by exact_mod_cast (show 4*(2:ℕ)^i ≤ r by omega)
  have hp : 0 < (2:ℝ)^i := by positivity
  have hax : (2:ℝ)^i < dist x.val a.val := by
    linarith only [ha,hd,hp,hx,dist_triangle_left a.val o x.val]
  have ha' : outside o r a := by change (r:ℝ) ≤ _; linarith only [ha,hd,hp]
  refine price_mean G S F hn fun z hz => ?_
  obtain ⟨hz₁,hz₂⟩ := hf z hz
  have hzx : (2:ℝ)^i < dist x.val (F z).val := by
    linarith only [hz₁,hd,hp,hx,dist_triangle_left (F z).val o x.val]
  have hz' : outside o r (F z) := by change (r:ℝ) ≤ _; linarith only [hz₁,hd,hp]
  refine (arm G hq hz' ha').trans ?_
  refine (add_le_add (ENNReal.ofReal_le_ofReal (hs.mixed hq' hzx hax))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (hs.ordinary hq' hz₂)) hloop)).trans_eq ?_
  have hC := hs.pos
  have hg := (Length.Return.Active.band τ).axial_pos (2^j)
  have hb := (Length.Return.Active.band τ).amplitude_pos (2^j)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold factor
  ring
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
end
