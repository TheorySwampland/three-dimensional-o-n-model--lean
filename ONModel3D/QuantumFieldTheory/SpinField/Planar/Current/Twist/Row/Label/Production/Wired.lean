module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.PairLabel

/-! Choose the separation of the exterior component first.
The two enlargement factors that protect the inner and outer small
tiles can then be taken after fixing the charge history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Jump (tile tile_subset tile_card tile_size)
open Diagonal (Local)
open NonGaussian.Qualification (amplitude)
open Weak (level)
open Arrival (place)

open Ring.Patch (oneRoot)

/-- The occupied time on the graph with one identified exterior
component. The clear window, unlike the ambient pressure bound, can
be chosen after fixing the charge record parameters. -/
def Wired (l₀ L₀ : ℕ) (ρ F V : ℝ) : Prop :=
  ∀ (β : Band) (n j : ℕ), j ≤ n → Weak.Peak β n →
    Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^j) →
    ∀ (N l L : ℕ), l₀ ≤ l → L₀ ≤ L → L * 2^j ≤ 2^n →
    ∀ (R : Finset ↥(box N)), R.Nontrivial → ∀ S : Finset (Option ↥(box N)),
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot R)
    ∀ w f, Remote.Frame G (oneRoot R) S f w (l*2^n) →
      (∀ x ∈ box (l*2^n), w+x ∈ box N) → ∀ z ∈ box (2*2^n), ∀ q, 0 ≤ q → q ≤ 1 →
      Linear.Clear (q ∘ oneRoot R) (w+z) (L*2^j) →
      Jump.full G q (oneRoot R ∘ place N w) β (2^n) →
      Timed G q (oneRoot R ∘ place N w) β z (2^j) 1 V

theorem ratio_size {i j d : ℕ} (hd : 10 ≤ d) (hij : i+d = j) :
    12*2^i ≤ (2:ℕ)^j ∧ 2^i ∣ 2^j ∧ (2:ℕ)^j ≤ 2^d * 2^i := by
  have he : (2:ℕ)^j = 2^d * 2^i := by rw [← pow_add,Nat.add_comm,hij]
  rw [he]
  exact ⟨Nat.mul_le_mul_right _ ((by decide : 12 ≤ (2:ℕ)^10).trans
    (Nat.pow_le_pow_right (by decide) hd)),dvd_mul_left ..,le_rfl⟩

theorem pair_of_clocks (ht : Current.BoundedTwist)
    (hc : ∀ {ρ F : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F → ∃ U > (0:ℝ), ∃ m, Clock ρ F U m)
    (hw : ∃ l₀, ∀ {ρ F : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F →
      ∃ V > (0:ℝ), ∃ L₀, Wired l₀ L₀ ρ F V) :
    ∃ l₀ : ℕ, 4 ≤ l₀ ∧ ∀ ρ : ℝ, 2 ≤ ρ → ρ < 3 → ∀ F : ℝ, 1 ≤ F →
      ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ ξ > (0:ℝ),
      ∃ ε > (0:ℝ), ∃ H : ℕ → ℝ, (∀ d, 0 < H d) ∧
      ∀ l ≥ l₀, ∀ L ≥ L₀, l < L → ∀ (β : Band) (n i j d N B : ℕ),
      10 ≤ d → i+d = j → L*2^j ≤ 2^n → Weak.Peak β n →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^i) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^j) →
      relative β (2^j) ≤ ε * relative β (2^i) →
      Remote.PairLabel β ξ (H d) N (2^n) (2^j) l L B := by
  obtain ⟨D₀,hwire⟩ := hw
  obtain ⟨D₁,hD₁,h₁⟩ := Weak.Exterior.frame ht
  obtain ⟨D₂,_,h₂⟩ := Weak.Identified.uniform ht
  let l₀ := max D₀ (max D₁ D₂ + 3)
  have hl₀ : 4 ≤ l₀ := by unfold l₀; omega
  refine ⟨l₀,hl₀,?_⟩
  intro ρ hρ hh F hF
  obtain ⟨U,hU,m,hfree⟩ := hc hρ hh hF
  obtain ⟨V,_,L₁,hpin⟩ := hwire hρ hh hF
  obtain ⟨A,hA,ha⟩ := free_anchor (zero_le_two.trans hρ) hh (zero_lt_one.trans_le hF)
  obtain ⟨A',_,ha'⟩ := h₁ hρ hh hF
  obtain ⟨e,he,K,hK,L₂,_,hlocal⟩ := h₂ hρ hh hF
  obtain ⟨L₃,_,hinner⟩ := inner
  let Z := max (max U (U*e)) (max V (V*e))
  have hZ : 0 < Z := hU.trans_le ((le_max_left ..).trans (le_max_left ..))
  let p : Price := ⟨e,K,Z,max A A',he,hK,hZ,hA.trans_le (le_max_left ..)⟩
  refine ⟨max 128 (max L₁ (max L₂ L₃)),le_max_left ..,fun ξ hξ =>
    ⟨p.threshold ξ,p.threshold_pos hξ,fun d => p.loss (2^d),
      fun d => p.loss_pos (one_le_pow₀ one_le_two),?_⟩⟩
  intro l hl L hL hl' β n i j d N B hd hij hs hp hi hj hdrop
  obtain ⟨hl₁,hl₂,hl₃⟩ : D₀ ≤ l ∧ D₁+3 ≤ l ∧ D₂+3 ≤ l := by unfold l₀ at hl; omega
  have h4 := hl₀.trans hl
  have h12 : 12 ≤ L := by omega
  have h6 := (Nat.mul_le_mul_right (2^j) (show 6 ≤ L by omega)).trans hs
  have hjn : j ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans h6)
  have hin : i ≤ n := by omega
  obtain ⟨hsep,hdiv,hsize⟩ := ratio_size hd hij
  have a : Pair p β ξ (2^d) (2^i) (2^j) :=
    ⟨one_le_pow₀ one_le_two,hsep,hdiv,hsize,hdrop⟩
  obtain ⟨hbase,hidentified⟩ := hlocal K le_rfl L (by omega)
  have houter := hinner L (by omega) β _ a.outer
  have hroom : 3 * 2^n ≤ l * 2^n := Nat.mul_le_mul_right _ (by omega)
  constructor
  · intro S
    refine a.remote _ id S hξ h4 hl' h12 hs ?_ ?_ ?_ ?_
    · intro w _ _ hm q hq
      cases j with
      | zero => omega
      | succ j =>
        exact enlarge (p := p) (β := β) (le_max_left ..)
          (ha β (2^n) j L (by omega) h6 hj N w
            (fun x hx => hm x (Critical.Cut.box_subset hroom hx)) q hq)
    · intro w _ _ _ z _ q _ _ hq _
      exact hbase β _ a.outer hj N w z q hq _ (Finset.Subset.refl _) (volume a.outer z)
    · intro w _ _ _ z _ q _ _ hq _
      exact hbase β _ a.positive hi N w z q hq _ (Finset.Subset.refl _) (volume a.positive z)
    · intro w _ _ _ z _ q hn hu hq _
      exact (hfree β _ a.outer hj hn hu (free_bulk h12 houter (q := q) hq)).adjust
        (β := β) he ((le_max_left ..).trans (le_max_left ..))
          ((le_max_right ..).trans (le_max_left ..))
  · intro R hR S
    refine a.remote _ (oneRoot R) S hξ h4 hl' h12 hs ?_ ?_ ?_ ?_
    · intro w f hf hm q hq
      cases j with
      | zero => omega
      | succ j =>
        exact enlarge (p := p) (β := β) (le_max_right ..)
          (ha' β n j hjn hp hj N l L hl₂ (by omega) h6 R hR S w f hf hm q hq)
    · intro w f hf hm z hz q _ hu hq hfull
      exact hidentified β n j hjn hp hj N l hl₃ R hR S w f hf hm z q hu hq hfull hz
        _ (Finset.Subset.refl _) (volume a.outer z)
    · intro w f hf hm z hz q _ hu hq hfull
      exact hidentified β n i hin hp hi N l hl₃ R hR S w f hf hm z q hu hq hfull hz
        _ (Finset.Subset.refl _) (volume a.positive z)
    · intro w f hf hm z hz q hn hu hq hfull
      exact (hpin β n j hjn hp hj N l L hl₁ (by omega) hs R hR S w f hf hm z hz q hn hu hq hfull).adjust
        (β := β) he ((le_max_left ..).trans (le_max_right ..))
          ((le_max_right ..).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
end
