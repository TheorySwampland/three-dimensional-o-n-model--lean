module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.PairLimit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Weight

/-! Choose one free box for each scale so that countably many statements hold at all later scales and in all larger boxes. For a fixed scale the pairing of two legs in the box converges to the free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic.Spatial (point)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η R M : ℝ} {n L j : ℕ} {a b : Point 2 → ℝ}

/-- Countably many eventual box statements hold along one choice of boxes. -/
theorem boxes (hv : Tendsto v f atTop) (P : ℕ → α → Finset Site → Prop)
    (h : ∀ k, ∀ᶠ i in f, ∀ᶠ Λ in atTop, P k i Λ) :
    ∃ Λ₀ : α → Finset Site, ∀ k, ∀ᶠ i in f, ∀ Λ, Λ₀ i ⊆ Λ → P k i Λ := by
  classical
  have hc (i : α) : ∃ Ω : Finset Site, ∀ k ≤ v i, (∀ᶠ Λ in atTop, P k i Λ) → ∀ Λ, Ω ⊆ Λ → P k i Λ := by
    have he : ∀ᶠ Λ in atTop, ∀ k ∈ Finset.range (v i+1), (∀ᶠ Λ in atTop, P k i Λ) → P k i Λ :=
      (eventually_all_finset _).mpr fun k _ => by
        by_cases hk : ∀ᶠ Λ in atTop, P k i Λ
        · exact hk.mono fun _ h _ => h
        · exact .of_forall fun _ h => (hk h).elim
    obtain ⟨Ω,hΩ⟩ := eventually_atTop.mp he
    exact ⟨Ω,fun k hk hP Λ hΛ => hΩ Λ hΛ k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hP⟩
  choose Λ₀ hΛ using hc
  refine ⟨Λ₀,fun k => ?_⟩
  filter_upwards [h k,hv.eventually_ge_atTop k] with i hi hk
  exact hΛ i k hk hi

def legBox (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ)
    (a b : Point 2 → ℝ) :=
  ∑ x : ↥Λ, inside Λ (leg ν n a) x * ∑ y : ↥Λ, inside Λ (leg ν n b) y *
    response (freeGraph betaChi_pos.le Λ) 1 x y

theorem variance_leg (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ)
    (a : Point 2 → ℝ) :
    variance (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n a)) 1 = legBox Λ ν n a a := rfl

theorem leg_zero {n : ℕ} (ha : ∀ X, a X ≠ 0 → ‖X‖ ≤ L) {x : Site} (hx : x ∉ box (L*2^n)) :
    leg ν n a x = 0 := by
  rw [leg]
  by_contra hn
  have h := ha _ (fun h0 => hn (by rw [h0,zero_div]))
  rw [Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)] at h
  exact hx (Critical.mem_box_norm.mpr (h.trans_eq (by push_cast; rfl)))

theorem sum_inside {Λ S : Finset Site} (hS : S ⊆ Λ) {F : Site → ℝ} (hF : ∀ x ∉ S, F x = 0) :
    ∑ x : ↥Λ, F x.val = ∑ x ∈ S, F x := by
  rw [Finset.sum_coe_sort Λ F]
  exact (Finset.sum_subset hS fun x _ hx => hF x hx).symm

theorem legBox_free {Λ : Finset Site} (h : box (L*2^n) ⊆ Λ) (ha : ∀ X, a X ≠ 0 → ‖X‖ ≤ L)
    (hb : ∀ X, b X ≠ 0 → ‖X‖ ≤ L) :
    legBox Λ ν n a b = ∑ x ∈ box (L*2^n), ∑ y ∈ box (L*2^n),
      leg ν n a x * leg ν n b y * freeResponse betaChi_pos.le Λ y x := by
  have hi (x : ↥Λ) : inside Λ (leg ν n a) x * ∑ y : ↥Λ, inside Λ (leg ν n b) y *
      response (freeGraph betaChi_pos.le Λ) 1 x y =
      (fun u : Site => ∑ y ∈ box (L*2^n), leg ν n a u * leg ν n b y * freeResponse betaChi_pos.le Λ y u) x.val := by
    dsimp only
    rw [← sum_inside (F := fun y => leg ν n a x.val * leg ν n b y * freeResponse betaChi_pos.le Λ y x.val) h
      fun y hy => by rw [leg_zero hb hy,mul_zero,zero_mul],Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [freeResponse,dite_eq_left ⟨y.property,x.property⟩,response_comm,mul_assoc]
    rfl
  rw [legBox,Finset.sum_congr rfl fun x _ => hi x]
  exact sum_inside (F := fun u : Site => ∑ y ∈ box (L*2^n), leg ν n a u * leg ν n b y *
    freeResponse betaChi_pos.le Λ y u) h fun x hx => Finset.sum_eq_zero fun y _ => by
      rw [leg_zero ha hx,zero_mul,zero_mul]

theorem legPair_sum (ha : ∀ X, a X ≠ 0 → ‖X‖ ≤ L) (hb : ∀ X, b X ≠ 0 → ‖X‖ ≤ L) :
    legPair ν n a b = ∑ x ∈ box (L*2^n), ∑ y ∈ box (L*2^n),
      leg ν n a x * leg ν n b y * twoPoint ν (x-y) := by
  rw [legPair,tsum_eq_sum (s := box (L*2^n) ×ˢ box (L*2^n)) fun x hx => ?_,Finset.sum_product]
  rw [Finset.mem_product,not_and_or] at hx
  rcases hx with h | h
  · rw [leg_zero ha h,zero_mul,zero_mul]
  · rw [leg_zero hb h,mul_zero,zero_mul]

theorem legBox_limit (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (ha : ∀ X, a X ≠ 0 → ‖X‖ ≤ L)
    (hb : ∀ X, b X ≠ 0 → ‖X‖ ≤ L) :
    Tendsto (fun Λ => legBox Λ ν n a b) atTop (𝓝 (legPair ν n a b)) := by
  have ht : Tendsto (fun Λ => ∑ x ∈ box (L*2^n), ∑ y ∈ box (L*2^n),
      leg ν n a x * leg ν n b y * freeResponse betaChi_pos.le Λ y x) atTop (𝓝 (legPair ν n a b)) := by
    rw [legPair_sum ha hb]
    refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => Tendsto.const_mul _ ?_
    have h := tendsto_freeResponse betaChi_pos.le (Ω := id) (l := atTop) (fun S => eventually_ge_atTop S) y x
    rw [← StatisticalMechanics.free_unique hν free_at_chi] at h
    exact h
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (box (L*2^n))] with Λ hΛ
  exact (legBox_free hΛ ha hb).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
