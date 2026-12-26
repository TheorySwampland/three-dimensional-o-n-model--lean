module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Check

/-! The slab principle with mixed colours. The outer word is split according to the
sites of its labels, and the inner test may be a whole linear combination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {κ δ L C η : ℝ}

/-- Quantitative form of the slab estimate with the reflecting plane above the test. -/
theorem Context.slab (H : Context i j β ν) (n : ℕ) (hκ : 0 < κ) (hδ : κ ≤ δ)
    (hL : 0 ≤ L) (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ R : ℕ in atTop, ∀ (A : Finset Site) (O : SpinConfiguration N → ℂ)
      (W : List (Label N)) (a b : Fin 3) (c : ℝ) (k : ℤ),
      a ≠ b → |c| ≤ L → (∀ x ∈ A, ‖x‖ ≤ L * R ∧ |(x a : ℝ) - c * R| ≤ δ * R) →
      Expression i j ν R (Fits i κ L R n A) C O →
      W.length ≤ n → Table i κ L R W →
      (∀ d ∈ W, 2 * δ * R ≤ |(d.site a : ℝ) - c * R|) →
      |(k:ℝ)| ≤ 2 * L * R → (∀ x ∈ A, 2 * x b ≤ k) → echo ν (.axis b) k O ≤ ζ →
        |(∫ σ, O σ * value i j ν R W σ ∂ν.toMeasure).re| ≤ η := by
  choose M hM hb using fun l : ℕ => H.bound (2 * (2 * n)) (κ / 8) (3 * (L + l) + l) (by positivity)
  obtain ⟨ζ,Λ,hζ,h1⟩ := slab_core (ν := ν) (L := L) (Growth.reflected H.state).1 hκ hδ
    (M := fun l => C * (C * M l)) (fun l => by have := hM l; positivity) hη
  have hsize : ∀ᶠ R : ℕ in atTop, 16 ≤ κ * R :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hκ).eventually_ge_atTop _
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [hsize,(Finset.eventually_all (Finset.range (Λ + 1))).mpr fun l _ => hb l]
    with R hsz hr A O W a b c k hab hc hA hO hn hW hd hk hs he
  let q (d : Label N) := decide ((d.site a : ℝ) ≤ c * R)
  let U (t : Bool) := if t then W.filter (fun d => !q d) else W.filter q
  have hU : (U false ++ U true).Perm W := List.filter_append_perm q W
  have hsub (t) : (U t).Sublist W := by
    cases t <;> exact List.filter_sublist
  have hbox (t : Bool) (x : Site) (hx : x ∈ support (U t)) :
      ‖x‖ ≤ L * R ∧ 2 * δ * R ≤ sgn t * (x a - c * R) := by
    obtain ⟨d,hdu,rfl⟩ := mem_support.mp hx
    have hw := (hsub t).subset hdu
    have h2 := hd d hw
    refine ⟨hW.size _ hw,?_⟩
    cases t
    · have h3 : (d.site a : ℝ) ≤ c * R := of_decide_eq_true (List.mem_filter.mp hdu).2
      rw [abs_of_nonpos (sub_nonpos.mpr h3)] at h2
      simpa [sgn] using h2
    · have h3 : ¬ (d.site a : ℝ) ≤ c * R := by simpa [q] using (List.mem_filter.mp hdu).2
      rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp h3).le)] at h2
      simpa [sgn] using h2
  have hT (l : ℕ) (hl : l ≤ Λ) :
      Checked ν (κ / 8) l R A O (fun t => support (U t)) (fun t => value i j ν R (U t)) (C * (C * M l)) :=
    checked (hO.mono (fun _ h => ⟨h.1,h.2.1.mono (by linarith) le_rfl,h.2.2⟩) le_rfl)
      hL (Nat.cast_nonneg l) hC (hM l).le (hr l (Finset.mem_range.mpr (by omega)))
      (fun t => (hsub t).length_le.trans hn) fun t => (hW.sublist (hsub t)).mono (by linarith) le_rfl
  have hscene : Scene κ δ L c R ⌊κ * R / 8⌋₊ A O
      (fun t => support (U t)) (fun t => value i j ν R (U t)) a b 1 :=
    { ne := hab
      sign := .inl rfl
      pos := hκ
      le := hδ
      center := hc
      size := hsz
      lower := by
        have := Nat.lt_floor_add_one (κ * R / 8)
        linarith
      upper := Nat.floor_le (by positivity)
      smooth := hO.continuous
      local_ := hO.local_ fun _ h => h.2.2
      smooth' := fun t => continuous_value _
      local' := fun t => local_value _
      inside := hA
      outside := hbox }
  have h2 := h1 c R _ A O _ _ a b 1 k hscene hT hk (fun x hx => by simpa using hs x hx) he
  simpa only [← mul_assoc,← value_perm hU,value_append] using h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
