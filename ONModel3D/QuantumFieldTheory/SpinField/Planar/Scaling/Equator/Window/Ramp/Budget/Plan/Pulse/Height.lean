module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Prefix

/-! # Integrating the magnetic increment over the panel height

The position and failed level of the fresh trial remain fixed as the
white reports move. Hence a single price function obtained by height
integration works for every continuation of each old record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open Magnetic (Tag old fresh)
open Scale (precision)
open NonGaussian (boxSum)

variable {ν μ : Channel.State} {R : ℕ} {N K : ℝ} {U V J P : Finset Site}

local notation "I" => Set.Icc (0:ℝ) 1

theorem accumulate {f g : ℝ → ℝ} {h : Site → ℝ → ℝ} {e a : ℝ} {m : Site → ℝ}
    (hf : IntegrableOn f I) (hg : IntegrableOn g I) (hh : ∀ x ∈ V, IntegrableOn (h x) I)
    (hb : ∀ s ∈ I, f s ≤ g s + e + a * ∑ x ∈ V, h x s * m x) :
    (∫ s in I, f s) ≤ (∫ s in I, g s) + e + a * ∑ x ∈ V, (∫ s in I, h x s) * m x := by
  let v := (volume : Measure ℝ).restrict I
  have hi (x : Site) (hx : x ∈ V) : Integrable (fun s => h x s * m x) v :=
    (hh x hx).mul_const _
  have he : Integrable (fun _ : ℝ => e) v := integrable_const _
  have hs := integrable_finsetSum V hi
  have ht : Integrable (fun s => g s + e) v := Integrable.add hg he
  have hr : Integrable (fun s => g s + e + a * ∑ x ∈ V, h x s * m x) v :=
    ht.add (hs.const_mul _)
  refine (integral_mono_ae hf hr (ae_restrict_of_forall_mem measurableSet_Icc hb)).trans_eq ?_
  rw [integral_add ht (hs.const_mul _),integral_add hg he,integral_const_mul,
    integral_finsetSum _ hi]
  have ho : (∫ _s in I, e) = e := by simp
  simp only [v,integral_mul_const,ho]

def payment (μ : Channel.State) (X : ℝ) (J P : Finset Site)
    (D : ℝ → Finset White.Tag) (L : Finset Tag) :=
  ∫ s in I, UniqueCFT.Entropy.cmi (Magnetic.H μ X) (old (truth P))
    (old (White.labels J (D s))) (fresh L)

def height (t : Grid ν R N) (W : Finset Site)
    (hμ : ResamplesWindow betaChi U μ) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (D : ℝ → Finset White.Tag)
    (hd : ∀ s ∈ I, ∀ d ∈ D s, d.1 ∈ U) (hv : V ⊆ U)
    (hm : ∀ j : Tag, j.2.1 ⊆ V → ∀ k, error μ j k ≤ error ν j k)
    (hk : 0 ≤ K)
    (hc : ∀ ω : t.Ω W, ∀ b : ↥(t.B W), ∀ i : ℕ, i < t.f → (t.tag W ω b i).2.1 ⊆ V)
    (hf : ∀ L, Grid.Inside V L → IntegrableOn
      (fun s => UniqueCFT.Entropy.cmi (Magnetic.H μ X) (old (truth P))
        (old (White.labels J (D s))) (fresh L)) I)
    (he : ∀ L, Grid.Inside V L → ∀ x ∈ V,
      IntegrableOn (fun s => price μ X U J P (D s) L x) I)
    (hb : ∀ L, Grid.Inside V L → (∑ x ∈ V, ∫ s in I, price μ X U J P (D s) L x) ≤
      K * (boxSum ν R / precision t.α ν R t.r)) :
    t.MagneticPrice W V (payment μ X J P D) (allowance t.C (order t.σ) / N^4) K where
  H L x := ∫ s in I, price μ X U J P (D s) L x
  error := div_nonneg (allowance_nonneg t.resolution.growth.constant_pos.le _) (by positivity)
  constant := hk
  cover := hc
  nonneg _ _ _ _ := integral_nonneg fun _ => price_nonneg ..
  budget := hb
  single L hL ω b i hi hn := by
    have hs := hc ω b i hi
    have ht : Grid.Inside V (insert (t.tag W ω b i) L) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hs
      exact hL _ h
    exact accumulate (hf _ ht) (hf _ hL) (he _ hL) fun s hy =>
      single t W ω b hi hμ X hp hj (hd s hy) (fun _ h => (hL _ h).trans hv) hv hs hn hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end
