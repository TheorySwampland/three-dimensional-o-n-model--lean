module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Derivative

/-! The pinned path operator is linear on continuous radial
weights. Commutation with each individual sweep implies commutation with
every second path, with no restriction on repeated sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair

open Function Stiffness
open Wick (mass through)
open scoped InnerProductSpace

open Large.Wick (path sweep continuous_path continuous_sweep path_unique path_eq sweep_comm
  sweep_linear sweep_sum sweep_add sweep_const_mul)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
  {f g : (V → ℝ) → ℝ}

def track (J : V → V → ℝ) (i j : V) (f : (V → ℝ) → ℝ) := path J (Mark.pin f j) i

theorem continuous_track (J : V → V → ℝ) (i j : V) (hf : Continuous f) :
    Continuous (track J i j f) := continuous_path (Mark.continuous_pin hf j) i

theorem track_zero (J : V → V → ℝ) (i j : V) : track J i j (fun _ => 0) = fun _ => 0 := by
  funext r
  have h : Mark.pin (fun _ => 0) j = fun _ _ => 0 := by funext x y; simp [Mark.pin]
  rw [track, h, Mark.path_zero]

theorem track_const_mul (J : V → V → ℝ) (i j : V) (c : ℝ) (hf : Continuous f) :
    track J i j (fun r => c * f r) = fun r => c * track J i j f r := by
  funext r
  unfold track
  rw [← Mark.path_const_mul c (Mark.continuous_pin hf j)]
  congr 1
  funext k s
  simp [Mark.pin, mul_ite]

theorem track_add (J : V → V → ℝ) (i j : V) (hf : Continuous f) (hg : Continuous g) :
    track J i j (fun r => f r + g r) = fun r => track J i j f r + track J i j g r := by
  funext r
  unfold track
  rw [← Mark.path_add (Mark.continuous_pin hf j) (Mark.continuous_pin hg j)]
  congr 1
  funext k s
  unfold Mark.pin
  split_ifs <;> simp

theorem track_sum {I : Type} (J : V → V → ℝ) (i j : V) (s : Finset I)
    {f : I → (V → ℝ) → ℝ} (hf : ∀ x, Continuous (f x)) :
    track J i j (fun r => ∑ k ∈ s, f k r) = fun r => ∑ k ∈ s, track J i j (f k) r := by
  funext r
  unfold track
  rw [← Mark.path_sum s (fun x => Mark.continuous_pin (hf x) j)]
  congr 1
  funext k z
  unfold Mark.pin
  split_ifs <;> simp

theorem track_linear (J : V → V → ℝ) (i j : V) (c : V → ℝ)
    {u : V → (V → ℝ) → ℝ} (hf : Continuous f) (hu : ∀ x, Continuous (u x)) :
    track J i j (fun r => f r + ∑ x, c x * u x r) =
      fun r => track J i j f r + ∑ x, c x * track J i j (u x) r := by
  have hc (x) : Continuous fun r => c x * u x r := continuous_const.mul (hu x)
  rw [track_add J i j hf (continuous_finsetSum _ fun x _ => hc x), track_sum J i j _ hc]
  simp only [track_const_mul J i j _ (hu _)]

private theorem commute (Φ : ((V → ℝ) → ℝ) → (V → ℝ) → ℝ)
    (hΦ : ∀ {g}, Continuous g → Continuous (Φ g))
    (hz : Φ (fun _ => 0) = fun _ => 0)
    (hl : ∀ (c : V → ℝ) {g : (V → ℝ) → ℝ} {u : V → (V → ℝ) → ℝ},
      Continuous g → (∀ x, Continuous (u x)) →
      Φ (fun r => g r + ∑ x, c x * u x r) = fun r => Φ g r + ∑ x, c x * Φ (u x) r)
    (hs : ∀ (k : V) {g}, Continuous g → Φ (sweep k g) = sweep k (Φ g))
    (hf : Continuous f) (i j : V) : Φ (track J i j f) = track J i j (Φ f) := by
  have hp := Mark.continuous_pin hf j
  have ht := continuous_path (J := J) hp
  refine path_unique (J := J) (f := fun x => Φ (track J x j f))
    (Mark.continuous_pin (hΦ hf) j) (fun x => hΦ (ht x)) (fun x => ?_) i
  have he : Φ (Mark.pin f j x) = Mark.pin (Φ f) j x := by
    have hpin (u : (V → ℝ) → ℝ) : Mark.pin u j x = if x = j then u else fun _ => 0 := by
      funext z
      unfold Mark.pin
      split_ifs <;> rfl
    rw [hpin, hpin]
    split_ifs
    · rfl
    · exact hz
  have hp' := Mark.continuous_step (J := J) hp ht x
  change Φ (path J (Mark.pin f j) x) = _
  rw [path_eq hp x, hs x hp', hl (J x) (hp x) ht, he]
  rfl

theorem sweep_track (J : V → V → ℝ) (i j k : V) (hf : Continuous f) :
    sweep k (track J i j f) = track J i j (sweep k f) := by
  refine commute (sweep k) (fun hg => continuous_sweep _ hg) ?_ ?_
    (fun l _ hg => sweep_comm k l hg) hf i j
  · funext r
    simp [Large.Wick.sweep]
  · intro c g u hg hu
    simpa only [one_mul] using sweep_linear k 1 c hg hu

theorem track_comm (J : V → V → ℝ) (i j k l : V) (hf : Continuous f) :
    track J i j (track J k l f) = track J k l (track J i j f) :=
  commute (track J i j) (fun hg => continuous_track J i j hg)
    (track_zero J i j) (fun c _ _ hg hu => track_linear J i j c hg hu)
    (fun x _ hg => (sweep_track J i j x hg).symm) hf k l

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair
end
