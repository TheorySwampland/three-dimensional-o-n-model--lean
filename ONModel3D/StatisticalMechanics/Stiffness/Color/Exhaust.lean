module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Compare
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Law
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The marked kernel of a box, averaged over the signs outside the box in a
larger one, counts the paths of the larger box which stay inside. It is
therefore at most the kernel of the larger box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open FixedCenter.Large.Wick (path signed)
open Mark (mass mass_pos pin continuous_mass continuous_pin pin_nonneg)

variable {β s : ℝ} {Λ Ω : Finset Site} {a : Site → ℝ} {x y : Site}

/-- Replace the amplitudes inside a region. -/
def splice (a : Site → ℝ) (r : ↥Λ → ℝ) (x : Site) : ℝ := if h : x ∈ Λ then r ⟨x, h⟩ else a x

theorem splice_in (a : Site → ℝ) (r : ↥Λ → ℝ) (i : ↥Λ) : splice a r i.val = r i :=
  dite_eq_left i.property

theorem splice_out (a : Site → ℝ) (r : ↥Λ → ℝ) (h : x ∉ Λ) : splice a r x = a x := dite_eq_right h

theorem splice_within (a : Site → ℝ) : splice a (within Λ a) = a := by
  funext x
  by_cases h : x ∈ Λ
  · exact splice_in a _ ⟨x, h⟩
  · exact splice_out a _ h

theorem within_splice_update (h : Λ ⊆ Ω) (a : Site → ℝ) (r : ↥Λ → ℝ) (i : ↥Λ) (t : ℝ) :
    within Ω (splice a (update r i t)) =
      update (within Ω (splice a r)) ⟨i.val, h i.property⟩ t := by
  funext j
  by_cases hj : j = ⟨i.val, h i.property⟩
  · subst hj
    rw [update_self]
    exact (splice_in a _ i).trans (update_self _ _ _)
  · rw [update_of_ne hj]
    change splice a (update r i t) j.val = splice a r j.val
    by_cases hm : j.val ∈ Λ
    · have hn : (⟨j.val, hm⟩ : ↥Λ) ≠ i := fun he =>
        hj (Subtype.ext (congrArg (Subtype.val : ↥Λ → Site) he))
      rw [splice_in a _ ⟨j.val, hm⟩, splice_in a _ ⟨j.val, hm⟩, update_of_ne hn]
    · rw [splice_out _ _ hm, splice_out _ _ hm]

theorem continuous_splice (a : Site → ℝ) : Continuous fun r : ↥Λ → ℝ => within Ω (splice a r) := by
  refine continuous_pi fun j => ?_
  by_cases hm : j.val ∈ Λ
  · exact (continuous_apply (⟨j.val, hm⟩ : ↥Λ)).congr fun r => (splice_in a r ⟨j.val, hm⟩).symm
  · exact continuous_const.congr fun r => (splice_out a r hm).symm

theorem outer_splice (β s : ℝ) (h : Λ ⊆ Ω) (a : Site → ℝ) (r : ↥Λ → ℝ) (τ : Site → Bool) :
    outer β s Ω (tinted τ (splice a r)) = outer β s Ω (tinted τ a) := by
  funext i
  refine congrArg (s + ·) (Finset.sum_congr rfl fun z hz => ?_)
  rw [tinted, splice_out a r fun hm => (Finset.mem_sdiff.mp hz).2 (h hm), tinted]

/-- The partition function of a region in the marked model. -/
theorem partition_eq (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (τ : Site → Bool) :
    Frozen.partition Λ (Frozen.bond β a) (Frozen.site s a) τ = 2 ^ Fintype.card ↥Λ *
      mass (inner β Λ) (outer β s Λ (tinted τ a)) (within Λ a) := by
  rw [mass, Mark.signSum, mul_div_cancel₀ _ (by positivity), Frozen.partition]
  refine Fintype.sum_equiv (Equiv.arrowCongr (.refl _) unitEquiv) _ _ fun b => ?_
  rw [one_mul, energy_eq, outer_merge, within_merge]
  rfl

/-- The energy of the bonds and sites which do not touch the smaller region. -/
def remote (β s : ℝ) (Λ Ω : Finset Site) (a : Site → ℝ) (ω : Site → Bool) : ℝ :=
  Frozen.energy Ω (Frozen.bond β a) (Frozen.site s a) ω -
    Frozen.energy Λ (Frozen.bond β a) (Frozen.site s a) ω

theorem remote_splice (β s : ℝ) (h : Λ ⊆ Ω) (a : Site → ℝ) (r : ↥Λ → ℝ) (ω : Site → Bool) :
    remote β s Λ Ω (splice a r) ω = remote β s Λ Ω a ω := by
  have he (b : Site → ℝ) : remote β s Λ Ω b ω =
      ∑ e ∈ incidentBonds Ω \ incidentBonds Λ, Frozen.bond β b e *
        (sign (ω e.1) * sign (ω (target e))) + ∑ x ∈ Ω \ Λ, Frozen.site s b x * sign (ω x) := by
    rw [remote, Frozen.energy, Frozen.energy, ← Finset.sum_sdiff (incident_mono h),
      ← Finset.sum_sdiff h]
    ring
  rw [he, he]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e hm => ?_) (Finset.sum_congr rfl fun x hx => ?_)
  · have hn := (Finset.mem_sdiff.mp hm).2
    rw [mem_incident, not_or] at hn
    rw [Frozen.bond, splice_out a r hn.1, splice_out a r hn.2, Frozen.bond]
  · rw [Frozen.site, splice_out a r (Finset.mem_sdiff.mp hx).2, Frozen.site]

/-- Average over the inner signs a function of the outer signs. -/
theorem partition_mul_plusBox (h : Λ ⊆ Ω) (β s : ℝ) (a : Site → ℝ) (r : ↥Λ → ℝ)
    {G : (Site → Bool) → ℝ} (hG : ∀ ω (c : ↥Λ → Bool), G (Frozen.merge ω c) = G ω) :
    Frozen.partition Ω (Frozen.bond β (splice a r)) (Frozen.site s (splice a r)) (fun _ => true) *
        plusBox β s (splice a r) Ω G =
      ∑ b : ↥Ω → Bool, Real.exp (remote β s Λ Ω a (Frozen.merge (fun _ => true) b)) *
        (G (Frozen.merge (fun _ => true) b) * mass (inner β Λ)
          (outer β s Λ (tinted (Frozen.merge (fun _ => true) b) a)) r) := by
  let K := Frozen.bond β (splice a r)
  let g := Frozen.site s (splice a r)
  let F (ω : Site → Bool) : ℝ := G ω * Frozen.partition Λ K g ω * Real.exp (-Frozen.energy Λ K g ω)
  have h1 (ω : Site → Bool) : Frozen.sample Λ K g ω F = 2 ^ Fintype.card ↥Λ * G ω := by
    have hp := (Frozen.partition_pos Λ K g ω).ne'
    rw [Frozen.sample_eq, div_eq_iff hp]
    have h2 (c : ↥Λ → Bool) : F (Frozen.merge ω c) *
        Real.exp (Frozen.energy Λ K g (Frozen.merge ω c)) = G ω * Frozen.partition Λ K g ω := by
      simp only [F, hG, Frozen.partition_merge]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_bool]
    push_cast
    ring
  have h3 : plusBox β s (splice a r) Ω F = 2 ^ Fintype.card ↥Λ * plusBox β s (splice a r) Ω G := by
    rw [plusBox, Frozen.plus, ← Frozen.sample_consistent h]
    simp only [K, g] at h1
    simp only [h1]
    exact Frozen.average_mul _ _ _
  have hc : (2:ℝ) ^ Fintype.card ↥Λ ≠ 0 := by positivity
  refine mul_left_cancel₀ hc ?_
  rw [mul_left_comm, ← h3, plusBox, Frozen.plus, Frozen.sample_eq,
    mul_div_cancel₀ _ (Frozen.partition_pos _ _ _ _).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let ω := Frozen.merge (fun _ => true) b
  have h4 : Frozen.partition Λ K g ω = 2 ^ Fintype.card ↥Λ * mass (inner β Λ)
      (outer β s Λ (tinted ω a)) r := by
    rw [partition_eq, outer_splice β s (Finset.Subset.refl Λ)]
    exact congrArg _ (congrArg _ (funext fun i => splice_in a r i))
  have h5 : Real.exp (remote β s Λ Ω a ω) =
      Real.exp (-Frozen.energy Λ K g ω) * Real.exp (Frozen.energy Ω K g ω) := by
    rw [← remote_splice β s h a r, ← Real.exp_add, remote]
    exact congrArg Real.exp (by ring)
  change F ω * Real.exp (Frozen.energy Ω K g ω) = _
  change _ = 2 ^ Fintype.card ↥Λ * (Real.exp (remote β s Λ Ω a ω) * (G ω * mass (inner β Λ)
    (outer β s Λ (tinted ω a)) r))
  rw [h5]
  simp only [F, h4]
  ring

theorem boxKernel_signed (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (ω : Site → Bool)
    (hx : x ∈ Λ) (hy : y ∈ Λ) : boxKernel β s Λ (tinted ω a) x y =
      Mark.kernel (inner β Λ) (outer β s Λ (tinted ω a)) (within Λ a) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [boxKernel_in β s _ hx hy]
  have h : within Λ (tinted ω a) = signed (fun i => unitEquiv (ω i.val)) (within Λ a) := by
    funext i
    rw [within, tinted, signed, coe_unitEquiv]
    rfl
  rw [h, Mark.kernel_signed]

/-- The averaged kernel of a box counts the open paths in this box, with the
partition function of the larger box at the last amplitudes. -/
theorem mass_mul_plusBox (β s : ℝ) (a : Site → ℝ) (h : Λ ⊆ Ω) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    mass (inner β Ω) (outer β s Ω a) (within Ω a) *
        plusBox β s a Ω (fun ω => boxKernel β s Λ (tinted ω a) x y) =
      path (inner β Λ) (fun k r => pin (mass (inner β Ω) (outer β s Ω a)) ⟨y, h hy⟩
        ⟨k.val, h k.property⟩ (within Ω (splice a r))) ⟨x, hx⟩ (within Λ a) := by
  let i : ↥Λ := ⟨x, hx⟩
  let j : ↥Λ := ⟨y, hy⟩
  let ι (k : ↥Λ) : ↥Ω := ⟨k.val, h k.property⟩
  have hι : Injective ι := fun k l hk => Subtype.ext (congrArg (Subtype.val : ↥Ω → Site) hk)
  let e (r : ↥Λ → ℝ) : ↥Ω → ℝ := within Ω (splice a r)
  let Z (ω : Site → Bool) := mass (inner β Λ) (outer β s Λ (tinted ω a))
  let D := mass (inner β Ω) (outer β s Ω a)
  let P (R : ↥Ω → ℝ) : ℝ := 2 ^ Fintype.card ↥Ω * D R
  let ω (b : ↥Ω → Bool) := Frozen.merge (Λ := Ω) (fun _ => true) b
  let q (b : ↥Ω → Bool) := Real.exp (remote β s Λ Ω a (ω b))
  have hP (r : ↥Λ → ℝ) : Frozen.partition Ω (Frozen.bond β (splice a r))
      (Frozen.site s (splice a r)) (fun _ => true) = P (e r) := by
    rw [partition_eq, outer_splice β s h, tinted_true]
  have hd (ψ : Site → Bool) (c : ↥Λ → Bool) :
      outer β s Λ (tinted (Frozen.merge ψ c) a) = outer β s Λ (tinted ψ a) := outer_merge β s a ψ c
  have h1 (r : ↥Λ → ℝ) : P (e r) = ∑ b, q b * Z (ω b) r := by
    have h2 := partition_mul_plusBox h β s a r (G := fun _ => 1) fun _ _ => rfl
    have h3 : plusBox β s (splice a r) Ω (fun _ => 1) = 1 :=
      Frozen.average_const (Frozen.sum_chance _ _ _ _) 1
    rw [h3, mul_one, hP] at h2
    simpa only [one_mul] using h2
  have h4 := partition_mul_plusBox h β s a (within Λ a)
    (G := fun ψ => boxKernel β s Λ (tinted ψ a) x y) fun ψ c => by
      simp only [boxKernel_signed β s Λ a _ hx hy, hd]
  have h10 : e (within Λ a) = within Ω a := by simp only [e, splice_within]
  rw [hP, splice_within, h10] at h4
  have h5 (b : ↥Ω → Bool) : boxKernel β s Λ (tinted (ω b) a) x y * Z (ω b) (within Λ a) =
      path (inner β Λ) (pin (Z (ω b)) j) i (within Λ a) := by
    rw [boxKernel_signed β s Λ a _ hx hy, Mark.kernel_eq_path]
    exact div_mul_cancel₀ _ (mass_pos _).ne'
  have h6 : ∑ b, q b * path (inner β Λ) (pin (Z (ω b)) j) i (within Λ a) =
      path (inner β Λ) (fun k r => pin P (ι j) (ι k) (e r)) i (within Λ a) := by
    have hc (b : ↥Ω → Bool) (k : ↥Λ) : Continuous (pin (Z (ω b)) j k) :=
      continuous_pin continuous_mass j k
    have h7 := Mark.path_sum (J := inner β Λ) Finset.univ
      (g := fun b k r => q b * pin (Z (ω b)) j k r) (fun b k => continuous_const.mul (hc b k)) i
        (within Λ a)
    have h8 : (fun (k : ↥Λ) (r : ↥Λ → ℝ) => ∑ b, q b * pin (Z (ω b)) j k r) =
        fun k r => pin P (ι j) (ι k) (e r) := by
      funext k r
      by_cases hk : k = j
      · subst hk
        simp only [pin, ite_true, h1]
      · have hn : ι k ≠ ι j := fun he => hk (hι he)
        simp only [pin, ite_eq_right hk, ite_eq_right hn, mul_zero, Finset.sum_const_zero]
    rw [h8] at h7
    rw [h7]
    exact Finset.sum_congr rfl fun b _ => (Mark.path_const_mul (q b) (hc b) i _).symm
  have h7 : (fun (k : ↥Λ) (r : ↥Λ → ℝ) => pin P (ι j) (ι k) (e r)) =
      fun k r => 2 ^ Fintype.card ↥Ω * pin D (ι j) (ι k) (e r) := by
    funext k r
    unfold pin
    split_ifs
    · rfl
    · rw [mul_zero]
  have hc : (2:ℝ) ^ Fintype.card ↥Ω ≠ 0 := by positivity
  refine mul_left_cancel₀ hc ?_
  rw [h7, Mark.path_const_mul (g := fun k r => pin D (ι j) (ι k) (e r)) _ fun k =>
    (continuous_pin continuous_mass (ι j) (ι k)).comp (continuous_splice a)] at h6
  refine Eq.trans ?_ h6
  rw [← mul_assoc]
  change 2 ^ Fintype.card ↥Ω * D (within Ω a) * _ = _
  refine h4.trans (Finset.sum_congr rfl fun b _ => congrArg _ (h5 b))

/-- The averaged kernel of a box is at most the kernel of a larger box. -/
theorem plusBox_boxKernel_le (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (h : Λ ⊆ Ω)
    (hx : x ∈ Λ) (hy : y ∈ Λ) :
    plusBox β s a Ω (fun ω => boxKernel β s Λ (tinted ω a) x y) ≤ boxKernel β s Ω a x y := by
  let ι : ↥Λ ↪ ↥Ω := ⟨fun k => ⟨k.val, h k.property⟩, fun k l hk =>
    Subtype.ext (congrArg (Subtype.val : ↥Ω → Site) hk)⟩
  have hD := mass_pos (J := inner β Ω) (ℓ := outer β s Ω a) (within Ω a)
  have h1 := path_embed_le (J := inner β Λ) (K := inner β Ω)
    (G := pin (mass (inner β Ω) (outer β s Ω a)) ⟨y, h hy⟩) ι
    (e := fun r => within Ω (splice a r)) (continuous_splice a)
    (fun r k t => within_splice_update h a r k t)
    (fun r k => splice_in a r k) (inner_nonneg hβ) (inner_nonneg hβ) (fun _ _ => le_rfl)
    (continuous_pin continuous_mass _) (pin_nonneg _) ⟨x, hx⟩ (r := within Λ a) fun k => ha k
  refine le_of_mul_le_mul_left ((mass_mul_plusBox β s a h hx hy).trans_le (h1.trans_eq ?_)) hD
  rw [splice_within, boxKernel_in β s a (h hx) (h hy), Mark.kernel_eq_path]
  exact (mul_div_cancel₀ _ hD.ne').symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
