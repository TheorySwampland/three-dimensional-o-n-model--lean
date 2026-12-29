module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Flux

/-! An inhomogeneous high-band path propagates each input from the point
where it enters. All suffixes share the same physical decay estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical Reference Module Finset
open Reference.Action Reference.Action.Series
open Meet.Reading.Orbit
open Letter.Packet.Field
open LocalTest (regular reverse)
open Meet.Restart.Layer (shiftMap shiftMap_zero shift_add reverse_shift)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Digit.Hole (ShiftedTail ancestor digit residue segmentMap)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
  {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "U" => reverse v.estimates
local notation "E" => regular v.fixed

private theorem shift_reverse (n : ℕ) (u : Site) (x : E) :
    S u ((U^n) x) = (U^n) (S ((width m)^n • u) x) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' U,mul_apply_eq_comp,← reverse_shift v.homogeneous v.estimates,ih,
      pow_succ,mul_smul,mul_apply_eq_comp]

private theorem segment_succ (u : Site) (j n : ℕ) (x : E) :
    segmentMap v (n+1) (residue m (n+1) (ancestor m j u)) x =
      U (S (digit m (j+n) u) (segmentMap v n (residue m n (ancestor m j u)) x)) := by
  have hd := Digit.Hole.digit_at_ancestor m j n u
  rw [Nat.add_comm n j] at hd
  simp only [segmentMap,LinearMap.comp_apply]
  rw [shift_reverse,← shift_add,hd,Digit.Hole.residue_succ,
    add_comm (residue m n (ancestor m j u)),pow_succ' U,mul_apply_eq_comp]

private theorem segment_zero (u : Site) (x : E) :
    segmentMap v 0 (residue m 0 u) x = x := by
  simp only [segmentMap,LinearMap.comp_apply,pow_zero,one_apply_eq_self,residue,
    Digit.Hole.ancestor_zero,one_nsmul,sub_self,shiftMap_zero]

private theorem forced_eq (u : Site) (n : ℕ) (y f : ℕ → E)
    (h : ∀ j < n, y (j+1) = U (S (digit m j u) (y j)) + f j) :
    y n = segmentMap v n (residue m n u) (y 0) +
      ∑ j ∈ range n, segmentMap v (n-(j+1)) (residue m (n-(j+1)) (ancestor m (j+1) u)) (f j) := by
  induction n with
  | zero => simp only [range_zero,sum_empty,add_zero,segment_zero]
  | succ n ih =>
    rw [h n (Nat.lt_succ_self _),ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      map_add,map_add,map_sum,map_sum,sum_range_succ,add_assoc]
    rw [show n+1-(n+1) = 0 from Nat.sub_self _,segment_zero]
    have hmain := segment_succ (v := v) u 0 n (y 0)
    simp only [Digit.Hole.ancestor_zero,zero_add] at hmain
    rw [hmain]
    congr 2
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have ha : j+1+(n-(j+1)) = n := by omega
    have hs : n+1-(j+1) = n-(j+1)+1 := by omega
    rw [hs,segment_succ,ha]

private theorem ready_at (hspace : ShiftedTail v) {T γ : ℝ}
    (hT : 3 ≤ T) (hγ : γ ≤ T) (L k p : ℕ) (hp : 2 ≤ p) :
    ∃ l q : ℕ, 2 ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ (u : Site) (n : ℕ), Ready m L u n →
        ∀ j d : ℕ, j+d ≤ n → ∀ x : E, readings v T x = 0 →
          Moment.size v.fixed k p (segmentMap v d (residue m d (ancestor m j u)) x).val ≤
            C * ((width m:ℝ)^(-γ))^d * Moment.size v.fixed l q x.val := by
  obtain ⟨l,q,hq,C,ρ,hC,hρ,hρ',h⟩ := ready_size v hspace hT L k p hp
  have hb : (1:ℝ) ≤ width m := one_le_two.trans v.wide.le
  have hT₀ : 0 ≤ (width m:ℝ)^(-T) := Real.rpow_nonneg (zero_le_one.trans hb) _
  have hscale : (width m:ℝ)^(-T)*ρ ≤ (width m:ℝ)^(-γ) :=
    (mul_le_of_le_one_right hT₀ hρ'.le).trans
      (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hγ))
  refine ⟨l,q,hp.trans hq,C,hC,fun u n hr j d hj x hx => (h u n hr j d hj x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hT₀ hρ.le) hscale d) hC)
    (Moment.size_nonneg ..)

variable {L M : ℕ} {T γ : ℝ}
  {P : Site → ℕ → Series (Fin r) (regular v.fixed) → Prop}
  {Y R : Site → ℕ → Series (Fin r) (regular v.fixed) → regular v.fixed}

theorem forced_growth (hspace : ShiftedTail v) (hT : 3 ≤ T) (hγ : γ ≤ T)
    (hReady : ∀ u n x, P u n x → Ready m L u n)
    (hP : ∀ u n x, P u (n+1) x → P u n x)
    (hkern : ∀ u n x, P u n x → readings v T (Y u n x) = 0 ∧ readings v T (R u n x) = 0)
    (hstep : ∀ u n x, P u (n+1) x → Y u (n+1) x = U (S (digit m n u) (Y u n x)) + R u n x)
    (hinit : ∀ k p, 2 ≤ p → ∃ G, Priced v M G ∧ ∀ u x, Moment.size v.fixed k p (Y u 0 x).val ≤ G x)
    (hR : ∀ k p, 2 ≤ p →
      Growth v M ((width m:ℝ)^(-γ)) P (fun u t x => Moment.size v.fixed k p (R u t x).val)) :
    ∀ k p, 2 ≤ p →
      Growth v M ((width m:ℝ)^(-γ)) P (fun u t x => Moment.size v.fixed k p (Y u t x).val) := by
  intro k p hp
  let θ := (width m:ℝ)^(-γ)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_two.trans v.wide)) _
  obtain ⟨l,q,hq,C,hC,hadvance⟩ := ready_at hspace hT hγ L k p hp
  obtain ⟨G,hG,hinit⟩ := hinit l q hq
  obtain ⟨N,H,hH,hH₀,hR⟩ := hR l q hq
  let B (x : Test) := C * max (G x) 0
  let D (x : Test) := C * θ⁻¹ * H x
  have hB (x : Test) : 0 ≤ B x := mul_nonneg hC (le_max_right _ _)
  have hD (x : Test) : 0 ≤ D x := mul_nonneg (mul_nonneg hC (inv_nonneg.mpr hθ.le)) (hH₀ x)
  refine ⟨N+1,fun x => B x+D x,
    (hG.max_zero.smul hC).add (hH.smul (mul_nonneg hC (inv_nonneg.mpr hθ.le))),
    fun x => add_nonneg (hB x) (hD x),?_⟩
  intro u n x hu
  have hprefix (j : ℕ) (hj : j ≤ n) : P u j x := by
    induction n with
    | zero => simpa only [Nat.eq_zero_of_le_zero hj] using hu
    | succ n ih =>
      rcases lt_or_eq_of_le hj with hj' | rfl
      · exact ih (hP u n x hu) (Nat.le_of_lt_succ hj')
      · exact hu
  have hz := hprefix 0 (Nat.zero_le _)
  have hready := hReady u n x hu
  have hy := forced_eq u n (fun j => Y u j x) (fun j => R u j x)
    (fun j hj => hstep u j x (hprefix (j+1) hj))
  let c := (n:ℝ)+1
  have hc : 1 ≤ c := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hb : Moment.size v.fixed k p (segmentMap v n (residue m n u) (Y u 0 x)).val ≤ θ^n * B x := by
    have h := hadvance u n hready 0 n (by rw [zero_add]) (Y u 0 x) (hkern u 0 x hz).1
    rw [Digit.Hole.ancestor_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ((hinit u x).trans (le_max_left (G x) (0:ℝ)))
      (mul_nonneg hC (pow_nonneg hθ.le _))).trans_eq ?_)
    dsimp only [B]
    ring
  let propagated (j : ℕ) := segmentMap v (n-(j+1))
    (residue m (n-(j+1)) (ancestor m (j+1) u)) (R u j x)
  have hf (j : ℕ) (hj : j ∈ range n) :
      Moment.size v.fixed k p (propagated j).val ≤ c^N * θ^n * D x := by
    have hj' := mem_range.mp hj
    have hprefix' := hprefix j hj'.le
    have hd := hadvance u n hready (j+1) (n-(j+1)) (by omega)
      (R u j x) (hkern u j x hprefix').2
    have he : θ^(n-(j+1))*θ^j = θ^n*θ⁻¹ := calc
      _ = θ^(n-(j+1)+j) := (pow_add ..).symm
      _ = (θ^(n-(j+1)+j)*θ)*θ⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hθ.ne',mul_one]
      _ = _ := by rw [← pow_succ,show n-(j+1)+j+1 = n by omega]
    refine hd.trans ((mul_le_mul_of_nonneg_left (hR u j x hprefix')
      (mul_nonneg hC (pow_nonneg hθ.le _))).trans ?_)
    calc
      _ = (j+1:ℝ)^N*(θ^n*D x) := by
        dsimp only [D]
        calc
          _ = ((j+1:ℝ)^N*C*H x)*(θ^(n-(j+1))*θ^j) := by ring
          _ = _ := by rw [he]; ring
      _ ≤ c^N*(θ^n*D x) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hj'.le) le_rfl) _)
        (mul_nonneg (pow_nonneg hθ.le _) (hD x))
      _ = _ := (mul_assoc ..).symm
  change Moment.size v.fixed k p (Y u n x).val ≤ c^(N+1)*θ^n*(B x+D x)
  rw [hy]
  refine (Insertion.Variation.size_add k hp _ _).trans
    ((add_le_add hb ((size_sum (v := v) _ propagated k hp).trans (sum_le_sum hf))).trans ?_)
  have hpow : 1 ≤ c^(N+1) := one_le_pow₀ hc
  have hcoef : (n:ℝ)*c^N ≤ c^(N+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg (zero_le_one.trans hc) _)
  simp only [sum_const,card_range,nsmul_eq_mul]
  change θ^n*B x+(n:ℝ)*(c^N*θ^n*D x) ≤ c^(N+1)*θ^n*(B x+D x)
  rw [mul_add]
  apply add_le_add
  · exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hθ.le _) (hB x)) hpow |>.trans_eq
      (mul_assoc _ _ _).symm
  · calc
      _ = ((n:ℝ)*c^N)*(θ^n*D x) := by ring
      _ ≤ c^(N+1)*(θ^n*D x) :=
        mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg hθ.le _) (hD x))
      _ = _ := (mul_assoc ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
