module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Size.Localized

/-! A uniform localized estimate for a family of translated reverse
maps extends to the full kernel of the same controlled readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Reference Critical MeasureTheory Meet.Reading Meet.Reading.Orbit
open Orbit.Moment (size price size_nonneg)
open Letter.Packet
open LocalTest (regular regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : regular hk →ₗ[ℝ] V}

private theorem moment_le {u r : ℕ} (hur : u ≤ r) (x : regular hk) :
    lpNorm x.val u q.toMeasure ≤ lpNorm x.val r q.toMeasure := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (regular_moment x r).ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hur))

theorem extend_local_size {G : ℕ → Site → Module.End ℝ (regular hk)}
    {Good : ℕ → Site → Prop} {a k p : ℕ} {c : ℕ → ℝ}
    (hp : 2 ≤ p) (hc₀ : ∀ t, 0 ≤ c t)
    (hG : ∀ t z, Extends (G t z)) (hJ : Controlled J)
    (ha : ∀ (t n : ℕ) (z : Site), Good t z → ∀ x : regular hk, J x = 0 → Localized n x →
      size hk k p (G t z x).val ≤ c t * (Orbit.weight a n * lpNorm x.val (↑(2*p:ℕ)) q.toMeasure)) :
    ∃ l r : ℕ, p ≤ r ∧ ∃ C ≥ (0:ℝ), ∀ (t : ℕ) (z : Site), Good t z →
      ∀ x : regular hk, J x = 0 →
        size hk k p (G t z x).val ≤ c t * (C * size hk l r x.val) := by
  obtain ⟨R,F,hR,hF⟩ := frame J
  obtain ⟨L,hL,hFbound⟩ := testLp_bound F (2*p) (by omega)
  obtain ⟨j,p₀,hp₀,M,hM,hJbound⟩ := hJ
  let r := max (2*p) p₀
  let l := a+(j+1)
  let C := Orbit.weight a R * (1+2*L*M)
  have hur : 2*p ≤ r := le_max_left _ _
  have hpr : p ≤ r := by omega
  have hpr₀ : p₀ ≤ r := le_max_right _ _
  have hr : 2 ≤ r := hp.trans hpr
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (weight_one ..)) (by positivity)
  refine ⟨l,r,hpr,C,hC,fun t z hg x hx => ?_⟩
  let y (n : ℕ) := piece x n - F (J (piece x n))
  have hy (n : ℕ) : Localized (R+n) (y n) :=
    ((piece_local x n).mono (Nat.le_add_left n R)).sub ((hR _).mono (Nat.le_add_right R n))
  have hzero (n : ℕ) : J (y n) = 0 := by
    dsimp only [y]
    rw [map_sub,hF n _ (piece_local x n),sub_self]
  have hsum : HasSum (fun n => (y n).val) x.val := by
    let G := ((regular hk).subtype.comp F).toContinuousLinearMap
    have hm := G.hasSum ((show Controlled J from ⟨j,p₀,hp₀,M,hM,hJbound⟩).read_sum x)
    rw [hx,map_zero] at hm
    have hh := (piece_absolute x).sum
    rw [piece_sum] at hh
    have hs' := hh.sub hm
    rw [sub_zero] at hs'
    refine hs'.congr_fun fun n => ?_
    change (piece x n).val - G (J (piece x n)) = (y n).val
    rfl
  let w (n : ℕ) := Orbit.weight a (R+n) * lpNorm (y n).val (↑(2*p:ℕ)) q.toMeasure
  have hw₀ (n : ℕ) : 0 ≤ w n := mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg
  have hw (n : ℕ) : w n ≤ C * price hk l r x.val n := by
    let U := lpNorm (piece x n).val r q.toMeasure
    let u := Orbit.weight (j+1) n
    have hU : 0 ≤ U := lpNorm_nonneg
    have hu : 1 ≤ u := weight_one ..
    have hread : ‖J (piece x n)‖ ≤ (2*M)*(u*U) := by
      refine (hJbound _).trans ?_
      have ht := (piece_local x n).size_le j hp₀
      refine (mul_le_mul_of_nonneg_left ht hM).trans ?_
      change M * (2*(u * lpNorm (piece x n).val p₀ q.toMeasure)) ≤ _
      rw [mul_left_comm M 2,← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (moment_le hpr₀ (piece x n)) (zero_le_one.trans hu))
        (mul_nonneg zero_le_two hM)
    have hlocal : lpNorm (y n).val (↑(2*p:ℕ)) q.toMeasure ≤ (1+2*L*M)*(u*U) := by
      have : Fact (1 ≤ ((2*p:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*p by omega)⟩
      change lpNorm (piece x n - F (J (piece x n))).val (↑(2*p:ℕ)) q.toMeasure ≤ _
      rw [← testLp_norm,map_sub]
      refine (norm_sub_le ..).trans ?_
      rw [testLp_norm,testLp_norm]
      have hu₀ := (moment_le hur (piece x n)).trans (le_mul_of_one_le_left hU hu)
      have hF₀ := (hFbound (J (piece x n))).trans (mul_le_mul_of_nonneg_left hread hL)
      exact (add_le_add hu₀ hF₀).trans_eq (by ring)
    change Orbit.weight a (R+n) * lpNorm (y n).val (↑(2*p:ℕ)) q.toMeasure ≤ _
    refine (mul_le_mul (weight_add a R n) hlocal lpNorm_nonneg
      (mul_nonneg (zero_le_one.trans (weight_one ..)) (zero_le_one.trans (weight_one ..)))).trans_eq ?_
    change Orbit.weight a R * Orbit.weight a n * ((1+2*L*M)*(u*U)) =
      C * (Orbit.weight l n * U)
    dsimp only [C,l,u,Orbit.weight]
    rw [pow_add]
    ring
  have hs := (Orbit.Moment.total hk l r hr x).summable.mul_left C
  have hws := Summable.of_nonneg_of_le hw₀ hw hs
  have ht (n : ℕ) : size hk k p (G t z (y n)).val ≤ c t * w n :=
    ha t (R+n) z hg (y n) (hzero n) (hy n)
  have hts := Summable.of_nonneg_of_le (fun n => size_nonneg ..) ht (hws.mul_left (c t))
  obtain ⟨G',hG'⟩ := hG t z
  have hps := G'.hasSum hsum
  simp only [hG'] at hps
  rw [← hps.tsum_eq]
  calc
    _ ≤ ∑' n, size hk k p (G t z (y n)).val := Letter.Center.Test.sum_le hp hps.summable hts
    _ ≤ ∑' n, c t * w n := hts.tsum_le_tsum ht (hws.mul_left _)
    _ = c t * ∑' n, w n := tsum_mul_left
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hws.tsum_le_tsum hw hs |>.trans_eq ?_) (hc₀ t)
      rw [tsum_mul_left]
      rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
