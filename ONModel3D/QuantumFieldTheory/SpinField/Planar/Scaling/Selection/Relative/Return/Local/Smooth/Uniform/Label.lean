module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Digit

/-! Each normalized label stays bounded along every ready path until its
own depth, with a constant independent of both depths. Only the remaining
normalization is visible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {T : ℝ} {k p : ℕ}

private theorem split_walk (V : Spectrum s T) {u : Site} {j l : ℕ} (hl : l < j) (x : Test) :
    let y (t : ℕ) := V.high (Band.Path.walk s u t x)
    Band.Path.walk s (Digit.Hole.ancestor m l u) (j-l) (y l) -
      Band.Path.walk s (Digit.Hole.ancestor m (l+1) u) (j-(l+1)) (y (l+1)) =
    Band.Path.walk s (Digit.Hole.ancestor m (l+1) u) (j-(l+1))
      (V.low (Band.Path.walk s u (l+1) x) - posterior s (linear (S (Digit.Hole.digit m l u))
        (V.low (Band.Path.walk s u l x)))) := by
  intro y
  let d := Digit.Hole.digit m l u
  have hw (z : Test) : Band.Path.walk s (Digit.Hole.ancestor m l u) (j-l) z =
      Band.Path.walk s (Digit.Hole.ancestor m (l+1) u) (j-(l+1)) (posterior s (linear (S d) z)) := by
    have h₁ : Band.Path.walk s (Digit.Hole.ancestor m l u) 1 z = posterior s (linear (S d) z) := by
      have h := Band.Path.walk_succ s (Digit.Hole.ancestor m l u) 0 z
      simp only [Band.Path.walk_zero,← Digit.Hole.digit_at_ancestor,Nat.zero_add] at h
      exact h
    rw [show j-l = 1+(j-(l+1)) by omega,← Band.Path.walk_add,h₁,← Digit.Hole.ancestor_add,
      Nat.add_comm 1 l]
  rw [hw,← walk_sub]
  congr 1
  simp only [y,V.high_apply,Band.Path.walk_succ,map_sub,d]
  abel

theorem walk_growth (h : Available s) (P : Label s) (D k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (n j : ℕ), j ≤ n → Band.Path.Ready m D u j →
      amount v M k p (Product.representative a M (Band.Path.walk s u j (P.input n))) ≤
        C*(b^P.growth)^(n-j) := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  let G := b^P.growth
  have hG₁ : 1 ≤ G := one_le_pow₀ hb.le
  have hG₀ : 0 < G := zero_lt_one.trans_le hG₁
  let T := max (3:ℝ) (P.growth+1)
  obtain ⟨V⟩ := h.2 T (le_max_left ..)
  let θ := b^(-T)
  have hθ : 0 ≤ θ := Real.rpow_nonneg hb₀.le _
  have hθG : θ*G < 1 := by
    have he : θ*G = b^(-T+(P.growth:ℝ)) := by
      rw [Real.rpow_add hb₀,Real.rpow_natCast]
    rw [he]
    refine Real.rpow_lt_one_of_one_lt_of_neg hb ?_
    have ht : (P.growth:ℝ)+1 ≤ T := le_max_right ..
    linarith only [ht]
  obtain ⟨N,l₁,q₁,hq₁,C₁,hC₁,hpath⟩ := Product.pathInput_bound V a M h.1 (γ := T) le_rfl D k hp
  obtain ⟨K₁,hK₁,hk₁⟩ := digit_growth a M V h.1 P l₁ hq₁
  obtain ⟨K₂,hK₂,hk₂⟩ := digit_growth a M V h.1 P k hp
  obtain ⟨l₂,q₂,hq₂,C₂,hC₂,hrep⟩ := rep_amount a M V h.1 l₁ hq₁
  obtain ⟨C₃,hC₃,hin⟩ := input_growth M P l₂ hq₂
  obtain ⟨E,hE,hd,hsum⟩ := forced_sum hθ hG₀ hθG N
  have hwalk (u : Site) (t : ℕ) (x : Test) (hr : Band.Path.Ready m D u t) (hx : V.Above a M T x) :
      amount v M k p (Product.representative a M (Band.Path.walk s u t x)) ≤
        (t+1:ℝ)^N*θ^t*(C₁*amount v M l₁ q₁ (Product.representative a M x)) := by
    have he : Product.representative a M (Band.Path.walk s u t x) = Product.representative a M
        (Band.Path.walk s u t (Product.representative a M x)) :=
      Product.representative_congr a M (((Product.representative_agrees a M x).symm.map
        (linear (S (Digit.Hole.residue m t u)))).map ((posterior s)^t))
    rw [he]
    exact (le_add_of_nonneg_left (amount_nonneg ..)).trans
      (hpath u t _ hr (above_rep a M V hx))
  refine ⟨(C₁*(C₂*C₃+K₁))*E+(C₁*(2*K₁))*E+K₂,by positivity,fun u n j hj hr => ?_⟩
  let x (t : ℕ) := Band.Path.walk s u t (P.input n)
  let F (t : ℕ) := amount v M k p (Product.representative a M
    (Band.Path.walk s (Digit.Hole.ancestor m t u) (j-t) (V.high (x t))))
  have hF (t : ℕ) : 0 ≤ F t := amount_nonneg ..
  have hstep (l : ℕ) (hl : l < j) :
      |F (l+1)-F l| ≤ (C₁*(2*K₁))*((j-(l+1):ℕ)+1:ℝ)^N*θ^(j-(l+1))*G^(n-l) := by
    refine (Product.representative_amount_diff a M k hp _ _).trans ?_
    rw [split_walk V hl]
    refine (hwalk _ _ _ (ready_shift hl hr) ?_).trans ?_
    · have he : V.low (x (l+1)) - posterior s (linear (S (Digit.Hole.digit m l u)) (V.low (x l))) =
          posterior s (linear (S (Digit.Hole.digit m l u)) (V.high (x l))) - V.high (x (l+1)) := by
        simp only [x,V.high_apply,Band.Path.walk_succ,map_sub]
        abel
      intro e he' i
      change V.entry a M i (V.low (x (l+1)) - posterior s
        (linear (S (Digit.Hole.digit m l u)) (V.low (x l)))) = 0
      rw [he,Band.Spectrum.entry,map_sub,map_sub]
      exact (congrArg₂ (·-·) ((((V.above_high a M T (x l)).shift _).step) e he' i)
        (V.above_high a M T (x (l+1)) e he' i)).trans (sub_zero _)
    · have hg : amount v M l₁ q₁ (Product.representative a M (V.low (x (l+1)) -
          posterior s (linear (S (Digit.Hole.digit m l u)) (V.low (x l))))) ≤ 2*K₁*G^(n-l) := by
        rw [Product.representative_sub]
        refine (Product.amount_sub v M l₁ hq₁ _ _).trans ?_
        have h₁ := (hk₁ u n (l+1) (by omega)).1
        have h₂ := (hk₁ u n l (by omega)).2
        have h₃ : G^(n-(l+1)) ≤ G^(n-l) := pow_le_pow_right₀ hG₁ (by omega)
        exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₃ hK₁)) h₂).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hC₁) (by positivity)).trans_eq ?_
      ring
  have hstart : |F 0| ≤ (C₁*(C₂*C₃+K₁))*E*G^(n-j) := by
    rw [abs_of_nonneg (hF 0)]
    have hx₀ : x 0 = P.input n := Band.Path.walk_zero ..
    have h₀ : amount v M l₁ q₁ (Product.representative a M (V.high (x 0))) ≤ (C₂*C₃+K₁)*G^n := by
      rw [V.high_apply,Product.representative_sub]
      refine (Product.amount_sub v M l₁ hq₁ _ _).trans ?_
      have h₁ := (hk₁ u n 0 (Nat.zero_le _)).1
      rw [Nat.sub_zero] at h₁
      rw [add_mul]
      refine add_le_add ?_ h₁
      rw [hx₀]
      exact ((hrep _).trans (mul_le_mul_of_nonneg_left (hin n) hC₂)).trans_eq (mul_assoc ..).symm
    refine (hwalk _ _ _ (ready_shift (Nat.zero_le j) hr) (V.above_high a M T _)).trans ?_
    rw [Nat.sub_zero]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hC₁) (by positivity)).trans ?_
    have hn : G^n = G^(n-j)*G^j := by rw [← pow_add,Nat.sub_add_cancel hj]
    calc
      _ = C₁*(C₂*C₃+K₁)*((j+1:ℝ)^N*(θ*G)^j)*G^(n-j) := by rw [hn,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd j) (by positivity))
        (by positivity)
  have hlast : |F j| ≤ |F 0| + (C₁*(2*K₁))*E*G^(n-j) := by
    have h₁ := hsum _ (by positivity) j n hj F hstep
    have h₂ := abs_add_le (F j-F 0) (F 0)
    rw [sub_add_cancel] at h₂
    linarith only [h₁,h₂]
  have hj' : F j = amount v M k p (Product.representative a M (V.high (x j))) := by
    simp only [F,Nat.sub_self,Band.Path.walk_zero]
  rw [abs_of_nonneg (hF j),hj'] at hlast
  have hx : Product.representative a M (x j) =
      Product.representative a M (V.high (x j)) + Product.representative a M (V.low (x j)) := by
    rw [V.high_apply,Product.representative_sub,sub_add_cancel]
  change amount v M k p (Product.representative a M (x j)) ≤ _
  rw [hx]
  refine (Product.amount_add v M k hp _ _).trans ((add_le_add
    (hlast.trans (add_le_add hstart le_rfl)) (hk₂ u n j hj).1).trans_eq ?_)
  ring

theorem input_walk_growth (h : Available s) (P : Label s) (D k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (n j : ℕ), j ≤ n → Band.Path.Ready m D u j →
      amount v M k p (Product.pathInput a M u j (P.input n)) ≤ C*(b^P.growth)^(n-j) := by
  obtain ⟨C,hC,h'⟩ := walk_growth a M h P D (k+1) hp
  refine ⟨4*2^k*((m:ℝ)+2)^(k+1)*C,by positivity,fun u n j hj hr => ?_⟩
  refine (Product.shift_amount v M k hp _ _).trans ?_
  have hd : ‖Digit.Hole.digit m j u‖ ≤ (m:ℝ) := mem_box_norm.mp (Digit.Hole.digit_mem m j u)
  rw [mul_assoc (4*2^k*((m:ℝ)+2)^(k+1))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add hd le_rfl) _) (by positivity)) (h' u n j hj hr) (amount_nonneg ..) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
