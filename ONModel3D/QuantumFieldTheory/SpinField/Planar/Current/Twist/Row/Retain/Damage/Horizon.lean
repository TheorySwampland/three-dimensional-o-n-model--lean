module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Periodic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Periodic

/-! On a periodic graph one large-side threshold works for all
admissible lists with bounded outer endpoint, including all choices
of the auxiliary law, entrance and test functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open Filter MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian Budget Height
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian.Threshold (free_at_chi)

open Region (position place place_position position_place place_mem mem_iff)
open Bridge.Prediction (region mem_region)
open Critical (mem_box_norm)

theorem Intact.of_ball {P : Side} {Ω : Type} [MeasurableSpace Ω]
    {z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω} {o : Cube P} {s n : ℕ}
    (hl : z.loc = position o) (he : z.ends ⊆ ball (3*s) o)
    (hq : Row.Fresh (ball (4*s) o) z.initial) (hP : 2*(4*s+1) < P.val)
    (hn : n ≤ s) : z.Intact o n := by
  intro x hx
  have hu : 2*(4*s) < P.val := by omega
  have hx' : z.loc x ∈ box (3*s) := by rw [hl]; exact mem_iff.mp (he hx)
  have hs : region (z.loc x) n ⊆ box (4*s) := by
    intro y hy
    have ht : y - z.loc x ∈ box n := mem_region.mp hy
    have hle : (n:ℝ) + ↑(3*s:ℕ) ≤ ↑(4*s:ℕ) := by
      exact_mod_cast (show n+3*s ≤ 4*s by omega)
    rw [mem_box_norm,← sub_add_cancel y (z.loc x)]
    exact (norm_add_le _ _).trans
      ((add_le_add (mem_box_norm.mp ht) (mem_box_norm.mp hx')).trans hle)
  exact ⟨fun i _ => by rw [hl,place_position],
    fun y hy => by rw [hl,position_place hu o (hs hy)],
    fun y hy => hq.2.2 _ (place_mem hu o (hs hy))⟩

variable {W : ℕ → Prop} {ρ r c ε : ℝ} {k₀ k : ℕ}

local notation "ν" => XY.freeState betaChi

theorem periodic_recovery_of_estimate {γ : ℝ}
    (h₀ : 0 < k₀) (hk : 0 < k) (hr : 0 ≤ r) (hg : r < γ) (hc : 0 < c) (he : 0 < ε)
    (hprice : ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ d > b,
      ∀ᶠ v : ℕ in atTop, W v → Height.Local.outerRecord ν v → Margin.Estimate ν ρ γ C d v) :
    ∃ m R : ℕ, ∀ N : ℕ, ∀ᶠ P : Side in atTop, ∀ {Ω : Type} [MeasurableSpace Ω]
      (z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω), z.graph = Region.graph P → z.initial ≤ 1 →
      z.rate = r → 17 ≤ z.K → ∀ {η : ℝ} {J : ℕ} {l : List Segment},
      0 ≤ η → Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
      ∀ (i : ℕ) (hi : i < l.length), m ≤ i → R ≤ l[i].v → W l[i].v →
        (z.atIndex l i hi).Valid → (z.atIndex l (i-m) (by omega)).Valid →
        (z.atIndex l (i-m) (by omega)).Full c →
        ∀ o : Cube P, z.Intact o (2^(m*max k₀ k) * 2^l[i].v) →
        (z.atIndex l i hi).Recovered ν ρ ε := by
  obtain ⟨m,R,hR⟩ := recovery_of_estimate free_at_chi h₀ hk hr hg hc he hprice
  refine ⟨m,R,fun N => ?_⟩
  classical
  let S := (Finset.Icc R N).filter fun v => W v ∧ Height.Local.outerRecord ν v
  have H : ∀ᶠ P : Side in atTop, ∀ v ∈ S, ∀ {Ω : Type} [MeasurableSpace Ω]
      (z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω), z.graph = Region.graph P → z.initial ≤ 1 →
      z.rate = r → 17 ≤ z.K → ∀ {η : ℝ} {J : ℕ} {l : List Segment},
      Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
      ∀ (i : ℕ) (hi : i < l.length), m ≤ i → l[i].v = v →
        (z.atIndex l i hi).Valid → (z.atIndex l (i-m) (by omega)).Valid →
        (z.atIndex l (i-m) (by omega)).Full c →
        ∀ o : Cube P, z.Intact o (2^(m*max k₀ k) * 2^v) →
        (z.atIndex l i hi).Recovered ν ρ ε := by
    refine (eventually_all_finset S).mpr fun v hv => ?_
    obtain ⟨hvn,hW,ho⟩ := Finset.mem_filter.mp hv
    obtain ⟨δ,hδ,hh⟩ := hR v (Finset.mem_Icc.mp hvn).1 hW ho
    filter_upwards [periodic_guard v hδ] with P hp
    intro Ω _ z hz hu' hr₀ hK η J l hL i hi hmi hv' hv₀ hw hf o hI
    refine hh z (Region.place o) hr₀ hK hL i hi hmi hv' hv₀ hw hf ?_
    subst v
    refine Guarded.of_largest fun x hx => ?_
    obtain ⟨hl,hr₁,hc₁⟩ := hI x hx
    exact hp z hz o x z.start z.initial _ hv₀.nonnegative hu' hl hr₁ hc₁
  filter_upwards [H] with P hp
  intro Ω _ z hz hu' hr₀ hK η J l hη hL i hi hmi hv hW hv₀ hw hf o hI
  have hs : l[i].v ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hv,hL.bounded _ (List.getElem_mem hi)⟩,
      hW,(hL.valid _ (List.getElem_mem hi)).record hη⟩
  exact hp _ hs z hz hu' hr₀ hK hL i hi hmi rfl hv₀ hw hf o hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
