module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Select
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Definition

/-! Uniform control of the residual radii after the first cut.
It suffices to check one chart at the largest possible radius.
The approximation tolerance is chosen simultaneously for the
finite set of admissible comparison distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open MeasureTheory NonGaussian Budget Height Bridge Filter
open Height.Local (outerRecord)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ γ C c ε r δ : ℝ}
    {d v : ℕ} {D : Finset ℕ}

section
variable {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
    {z : Stage I E Ω} {P : Site → I}

def Guarded (z : Stage I E Ω) (P : Site → I)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ d ∈ D, ∀ x ∈ z.ends,
    Margin.Guard ν (2^d) z.s.v (z.probe P x z.start z.initial) δ

theorem Guarded.remaining (hg : z.Guarded P ν D δ) (hd : d ∈ D)
    {x : I} (hx : x ∈ z.ends) {q : I → ℝ} (hq : z.Clear x d q) (a : I) :
    Margin.Guard ν (2^d) z.s.v (z.probe P x a q) δ := by
  have h := hg d hd x hx
  refine ⟨hq.1,hq.2.1.trans h.upper,h.left,h.right,?_,h.inside,h.strong⟩
  intro y hy
  exact (hq.2.2 (P y) (by rw [show z.loc (P y) = y from h.right y hy]; exact hy)).trans
    (h.clock y hy)
end

/-- The local tolerance may depend on the scale. It is simultaneous
for all origins and all members of the finite comparison range. -/
theorem uniform_price (h : ∀ d ∈ D, Margin.Estimate ν ρ γ C d v) :
    ∃ δ > (0:ℝ), ∀ d ∈ D, ∀ S : Arrival,
      Margin.Guard ν (2^d) v S δ → S.Small ν ρ v (C*(2:ℝ)^(-γ*d)) := by
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have ha : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ d ∈ D, ∀ S : Arrival,
      Margin.Guard ν (2^d) v S δ → S.Small ν ρ v (C*(2:ℝ)^(-γ*d)) := by
    refine (eventually_all_finset D).mpr fun d hd => ?_
    obtain ⟨ε,he,hh⟩ := h d hd
    filter_upwards [hp,(eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with δ hδ hle S hg
    exact hh S (hg.mono hδ hle.le)
  exact (hp.and ha).exists

open StatisticalMechanics.PhaseDiagram
open Bridge.Prediction (region region_mono)

private theorem smaller_inside {I E : Type} {g : Bridge.Graph I E}
    {P : Site → I} {Y Z : Finset Site} (h : Margin.Inside g P Y) (hz : Z ⊆ Y) :
    Margin.Inside g P Z := by
  obtain ⟨κ,hκ⟩ := h
  let ι : ↥(XY.Current.internalBonds Z) ↪ ↥(XY.Current.internalBonds Y) :=
    ⟨fun e => ⟨e.val,XY.Current.mem_internal.mpr
      ⟨hz (XY.Current.mem_internal.mp e.property).1,hz (XY.Current.mem_internal.mp e.property).2⟩⟩,
     fun _ _ he => Subtype.ext (congrArg (fun e : ↥(XY.Current.internalBonds Y) => e.val) he)⟩
  exact ⟨ι.trans κ,fun e => hκ (ι e)⟩

private theorem smaller {S : Arrival} {m n : ℕ} (h : Margin.Guard ν m v S δ)
    (hn : n ≤ m) : Margin.Guard ν n v S δ := by
  let Z := region S.o (n * 2^v)
  let Y := region S.o (m * 2^v)
  have hz : Z ⊆ Y := region_mono S.o (Nat.mul_le_mul_right _ hn)
  refine ⟨h.nonneg,h.upper,fun i hi => h.left i (hz hi),fun i hi => h.right i (hz hi),
    fun i hi => h.clock i (hz hi),smaller_inside h.inside hz,h.strong⟩

/-- Checking the largest panel suffices for all admissible depths. -/
theorem Guarded.of_largest {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E]
    [DecidableEq I] {z : Stage I E Ω} {P : Site → I} {m k₀ k : ℕ}
    (h : ∀ x ∈ z.ends,
      Margin.Guard ν (2^(m * max k₀ k)) z.s.v (z.probe P x z.start z.initial) δ) :
    z.Guarded P ν (depths m k₀ k) δ :=
  fun _ hd x hx => smaller (h x hx)
    (Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp hd).2)

variable {k₀ k : ℕ}

theorem recovery_of_estimate {W : ℕ → Prop}
    (hν : IsFreeBoundaryState betaChi ν) (h₀ : 0 < k₀) (hk : 0 < k)
    (hr : 0 ≤ r) (hg : r < γ) (hc : 0 < c) (he : 0 < ε)
    (hprice : ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ d > b,
      ∀ᶠ v : ℕ in atTop, W v → outerRecord ν v → Margin.Estimate ν ρ γ C d v) :
    ∃ m R : ℕ, ∀ v ≥ R, W v → outerRecord ν v →
    ∃ δ > (0:ℝ), ∀ {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
      (z : Stage I E Ω) (P : Site → I), z.rate = r → 17 ≤ z.K →
      ∀ {X : ℕ → ℝ} {η : ℝ} {J N : ℕ} {l : List Segment},
      Admissible X η k₀ k J N l → ∀ (i : ℕ) (hi : i < l.length), m ≤ i →
        l[i].v = v → (z.atIndex l i hi).Valid →
        (z.atIndex l (i-m) (by omega)).Valid →
        (z.atIndex l (i-m) (by omega)).Full c →
        (z.atIndex l i hi).Guarded P ν (depths m k₀ k) δ →
        (z.atIndex l i hi).Recovered ν ρ ε := by
  obtain ⟨C,b,hC,hp⟩ := hprice
  obtain ⟨m,hm,ha⟩ := recovery (ρ := ρ) hν h₀ hk hr hg hc hC he b
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_all_finset (depths m k₀ k)).mpr
    fun d hd => hp d (hm d hd))
  refine ⟨m,R,fun v hv hW ho => ?_⟩
  obtain ⟨δ,hδ,hs⟩ := uniform_price (D := depths m k₀ k)
    (fun d hd => hR v hv d hd hW ho)
  refine ⟨δ,hδ,?_⟩
  intro I E Ω _ _ _ _ z P hz hK X η J N l hL i hi hmi hi' hv' hw hf hG
  refine ha z hz hK hL i hi hmi hv' hw hf fun d hd => ?_
  subst v
  exact priced_of_small P fun x hx q hq a =>
    hs d hd _ (hG.remaining hd hx hq a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
