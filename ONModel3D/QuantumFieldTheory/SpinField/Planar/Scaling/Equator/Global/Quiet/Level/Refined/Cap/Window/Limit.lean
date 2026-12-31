module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Price

/-! The limit of a half edge is independent of the auxiliary
partitions. All rates and atomic tests are local to the belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x y Ω : H}
    {E T : Set ℂ} {a b r s u κ : ℝ} {step v w : ℕ → ℝ}

def Series (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (step : ℕ → ℝ)
    (E T : Set ℂ) (v : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ),
      Measurement M x Ω u (step n) E T D f ∧ v n = read u (step n) E D f

structure Plan (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (step : ℕ → ℝ)
    (E T : Set ℂ) : Prop where
  atoms : ∀ᶠ n in atTop, Atoms M x T (step n / 8)
  rates : ∃ c : ℕ → ℝ, Summable (fun n => c n / min (step n) (step (n+1))) ∧
    ∀ᶠ n in atTop, step n ≤ 2 * step (n+1) ∧ step (n+1) ≤ 2 * step n ∧ 0 ≤ c n ∧
      Rate M x Ω (envelope u) E T (step n) (step (n+1)) (c n)

def edge (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (step : ℕ → ℝ) (E T : Set ℂ) :=
  if h : ∃ l, ∃ v, Series M x Ω u step E T v ∧ Tendsto v atTop (𝓝 l) then h.choose else 0

theorem Plan.of_budget (h : Reading.Detects M x) (hs : Tendsto step atTop (𝓝[>] 0))
    (hb : Surface.Budget M x Ω u step E) (T : Set ℂ) : Plan M x Ω u step E T := by
  obtain ⟨c,hc,hh⟩ := hb
  refine ⟨?_,c,hc,?_⟩
  · filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn
    exact detected h T (div_pos hn (by norm_num))
  filter_upwards [hh] with n hn
  exact ⟨hn.1,hn.2.1,hn.2.2.1,fun U A B h _ => hn.2.2.2 U A B h⟩

local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]

theorem summable (h : State G y s) (he : Circles (frontier E))
    (g : Plan P x G.vacuum u step E T)
    (hv : Series P x G.vacuum u step E T v) (hw : Series P x G.vacuum u step E T w) :
    Summable (fun n => |v n - w (n+1)|) := by
  obtain ⟨C,_,hC⟩ := Refinement.length_exists he
  obtain ⟨c,hc,hh⟩ := g.rates
  refine Summable.of_norm_bounded_eventually_nat (hc.mul_left (C * Boundary.multiplier 40 40)) ?_
  have ha := g.atoms
  filter_upwards [hv,(tendsto_add_atTop_nat 1).eventually hw,hh,ha,
    (tendsto_add_atTop_nat 1).eventually ha] with n hn hk hs hi hj
  obtain ⟨ι,_,_,D,f,m,hm⟩ := hn
  obtain ⟨γ,_,_,L,l,k,hl⟩ := hk
  have hh : Atoms P x T (min (step n/8) (step (n+1)/8)) := by
    rcases le_total (step n/8) (step (n+1)/8) with h₁|h₁
    · rwa [min_eq_left h₁]
    rwa [min_eq_right h₁]
  rw [Real.norm_of_nonneg (abs_nonneg _),← mul_div_assoc,hm,hl]
  exact (le_div_iff₀ (lt_min m.step k.step)).mpr
    (price h m k hh hs.1 hs.2.1 hC hs.2.2.1 hs.2.2.2)

theorem limit (h : State G y s) (he : Circles (frontier E))
    (g : Plan P x G.vacuum u step E T) (hv : Series P x G.vacuum u step E T v) :
    Tendsto v atTop (𝓝 (edge P x G.vacuum u step E T)) := by
  have hc : CauchySeq v := cauchySeq_of_summable_dist
    (by simpa only [Real.dist_eq] using summable h he g hv hv)
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
  have hm : ∃ r, ∃ w, Series P x G.vacuum u step E T w ∧ Tendsto w atTop (𝓝 r) := ⟨l,v,hv,hl⟩
  rw [edge,dite_eq_left hm]
  obtain ⟨w,hw,ht⟩ := hm.choose_spec
  have h₁ := (hl.sub (ht.comp (tendsto_add_atTop_nat 1))).abs
  have h₂ := (summable h he g hv hw).tendsto_atTop_zero
  exact (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique h₁ h₂))) ▸ hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end
