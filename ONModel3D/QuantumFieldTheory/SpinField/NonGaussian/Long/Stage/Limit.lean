module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Index

/-! At every admissible index the cone estimate implies the desired bound for the original retained masses. Thresholds for the history length and the scale remain independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
def BoundOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : ℝ) (D L k₀ : ℕ)
    (η τ δ : ℝ) (J k I V : ℕ) (P : ℕ → Prop) :=
  ∀ᶠ N : ℕ in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) N →
    ∀ l : List Segment, Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
      ∀ᶠ Λ : Finset Site in atTop, ∀ a : ↥Λ, a.val = -pole D (2^N) →
        let H := retained law a L (2^N) (1-τ/2) K 3 δ k₀ k l
        ∀ i : ℕ, ∀ hi : i < l.length, I ≤ i → V ≤ l[i].v → l[i].long = true → P l[i].v →
          H (i+1) ≤ ENNReal.ofReal (cost ν τ k l[i]) * H i

namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

variable {K δ η ξ A d C τ : ℝ} {k₀ k J N D L i : ℕ} {l : List Segment}

def ConeBoundOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : ℝ) (D L k₀ : ℕ)
    (η τ δ : ℝ) (J k : ℕ) (V c A ξ : ℝ) (P : ℕ → Prop) :=
  ∃ I R : ℕ, ∀ᶠ N : ℕ in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) N →
    ∀ l : List Segment, Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
      ∀ᶠ Λ : Finset Site in atTop, ∀ a : ↥Λ, a.val = -pole D (2^N) →
        ∀ i : ℕ, ∀ hi : i < l.length, I ≤ i → R ≤ l[i].v → l[i].long = true → P l[i].v →
          (atIndex a L N K δ τ k₀ k J l i hi).Survives ν V c A ξ (delay ξ k)

def ConeBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : ℝ) (D L k₀ : ℕ)
    (η τ δ : ℝ) (J k : ℕ) (V c A ξ : ℝ) :=
  ∃ I R : ℕ, ∀ᶠ N : ℕ in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) N →
    ∀ l : List Segment, Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
      ∀ᶠ Λ : Finset Site in atTop, ∀ a : ↥Λ, a.val = -pole D (2^N) →
        ∀ i : ℕ, ∀ hi : i < l.length, I ≤ i → R ≤ l[i].v → l[i].long = true →
          (atIndex a L N K δ τ k₀ k J l i hi).Survives ν V c A ξ (delay ξ k)

def Medium (ν : ProbabilityMeasure (SpinConfiguration 2)) (η d ρ U ε : ℝ) (u k v : ℕ) :=
  IsRecord (dyadicLog (boxSum ν)) (1+η) v →
    Mean ν d v ∧ Layer.Fast ν ρ U ε k v ∧ u+k ≤ v

structure Guard (K δ c : ℝ) (k₀ k J B u ℓ : ℕ) : Prop where
  large : 8 ≤ K
  intact : (↑(B*16:ℕ):ℝ)+1 ≤ K
  small : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000
  positive : 0 < δ
  short : 0 < k₀
  long : 0 < k
  low : 0 < c
  high : c ≤ 1
  drift : 3100*(δ + 1/(k₀:ℝ)^2 * (3/4)^J) ≤ c/16
  gap : 120 ≤ c * (2:ℝ)^ℓ
  layer : 100*(K+6) ≤ (2:ℝ)^ℓ
  width : 16*(B:ℝ) ≤ c*2^u
  delay : 0 < ℓ

theorem Guard.setup (h : Guard K δ c k₀ k J B u ℓ) (hν : IsFreeBoundaryState betaChi ν)
    (hB : Prediction.Shrink ν B) (hd : 0 < d) (hρ : 0 ≤ ρ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hM : 0 < M) (hrate : Layer.Rate ν ρ M)
    (hL : Admissible (dyadicLog (boxSum ν)) η k₀ k J N l)
    (hΩ : Local.Room Λ L N (B*16)) (a : ↥Λ) (τ : ℝ) (hi : i < l.length)
    (hl : l[i].long = true) (hm : Medium ν η d ρ U ε u k l[i].v) :
    (atIndex a L N K δ τ k₀ k J l i hi).Setup ν B u ℓ c V ρ M U ε d := by
  have hz := at_valid hL h.large h.positive h.short h.long h.small hi hl a L τ
  have hv := hL.valid l[i] (List.getElem_mem hi)
  rw [Segment.Valid,ite_eq_left hl] at hv
  obtain ⟨hm,hf,hu⟩ := hm hv.2
  refine ⟨hz,hB,hrate,hρ,hM,hV,hU,ready hz h.low h.high h.drift h.gap h.layer hu
    h.width h.delay,hf,?_,hd⟩
  exact full hν hB rfl hΩ (hL.bounded _ (List.getElem_mem hi)) h.intact hm

theorem pass_on {P Q : ℕ → Prop} (h : Guard K δ c k₀ k J B u (delay ξ k)) (hν : IsFreeBoundaryState betaChi ν)
    (hB : Prediction.Shrink ν B) (hd : 0 < d) (hρ : 0 ≤ ρ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hM : 0 < M) (hrate : Layer.Rate ν ρ M)
    (hg : Growth (dyadicLog (boxSum ν)) C) (hξ : 0 ≤ ξ) (hA : 0 ≤ A)
    (hm : ∀ᶠ v : ℕ in atTop, Q v → Medium ν η d ρ U ε u k v)
    (hc : Closes (boxSum ν) (envelope A d C) (factor K δ M ρ V U u) ξ ε τ k)
    (ht : ConeBoundOn ν K D L k₀ η τ δ J k V c A ξ P) :
    ∃ I R : ℕ, Long.BoundOn ν K D L k₀ η τ δ J k I R (fun v => P v ∧ Q v) := by
  obtain ⟨I,H,he⟩ := ht
  obtain ⟨R,hR⟩ := eventually_atTop.mp hm
  refine ⟨I,max H R,?_⟩
  filter_upwards [he] with n hn hr l hl
  filter_upwards [hn hr l hl,Local.room L n (B*16)] with Ω hΩ hr a ha
  intro T i hi hi₀ hv hk hpq
  obtain ⟨hlower,hupper⟩ := max_le_iff.mp hv
  have hs := h.setup hν hB hd hρ hU hV hM hrate hl hr a τ hi hk (hR _ hupper hpq.2)
  have hb := hs.finish hν hg hξ hA rfl hc (hΩ a ha i hi hi₀ hlower hk hpq.1)
  obtain ⟨h₁,h₂⟩ := at_mass a L n K δ τ k₀ k J l i hi
  rw [h₁,h₂] at hb
  exact hb

theorem pass (h : Guard K δ c k₀ k J B u (delay ξ k)) (hν : IsFreeBoundaryState betaChi ν)
    (hB : Prediction.Shrink ν B) (hd : 0 < d) (hρ : 0 ≤ ρ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hM : 0 < M) (hrate : Layer.Rate ν ρ M)
    (hg : Growth (dyadicLog (boxSum ν)) C) (hξ : 0 ≤ ξ) (hA : 0 ≤ A)
    (hm : ∀ᶠ v : ℕ in atTop, Medium ν η d ρ U ε u k v)
    (hc : Closes (boxSum ν) (envelope A d C) (factor K δ M ρ V U u) ξ ε τ k)
    (ht : ConeBound ν K D L k₀ η τ δ J k V c A ξ) :
    ∃ I R : ℕ, Long.Bound ν K D L k₀ η τ δ J k I R := by
  have ht' : ConeBoundOn ν K D L k₀ η τ δ J k V c A ξ (fun _ => True) := by
    obtain ⟨I,R,he⟩ := ht
    refine ⟨I,R,?_⟩
    filter_upwards [he] with n hn hr l hl
    filter_upwards [hn hr l hl] with Ω hΩ a ha i hi hi₀ hv hk _
    exact hΩ a ha i hi hi₀ hv hk
  obtain ⟨I,R,he⟩ := pass_on (Q := fun _ => True) h hν hB hd hρ hU hV hM hrate hg hξ hA
    (hm.mono fun _ h _ => h) hc ht'
  refine ⟨I,R,?_⟩
  filter_upwards [he] with n hn hr l hl
  filter_upwards [hn hr l hl] with Ω hΩ a ha T i hi hi₀ hv hk
  exact hΩ a ha i hi hi₀ hv hk ⟨trivial,trivial⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
