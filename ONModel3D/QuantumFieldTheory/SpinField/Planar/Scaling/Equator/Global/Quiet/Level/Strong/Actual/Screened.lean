module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Separation

/-! Removing the cutoff from unit field vectors preserves both
estimates on the physical net. The two enlarged partners need exact
duality, while the ordinary information and the output side do not. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter MeasureTheory StatisticalMechanics Equator.Loop.Time
open Light (Index)
open Light.Plane (localNet realize)
open Condition.Quantum (state)
open NonGaussian (betaChi)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index}

def Screened (J : H →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer) (t : ℕ → ℝ)
    (U : Ultrafilter ℕ) (x : H) (K b ε : ℝ) : Prop :=
  ∃ v : ℕ → H, Tendsto v atTop (𝓝 x) ∧ (∀ m, ‖v m‖ = 1) ∧
    ∀ᶠ m in atTop, ∃ F, Light.Ultra.vector V (state F) = J (v m) ∧
      ∀ᶠ i in U, ∀ᶠ n in atTop, Screen (Real.exp (-t i)) (F i n) K b ε

def DualAt (M : Set ℂ → VonNeumannAlgebra H) (D : Set ℂ) : Prop :=
  (M (closure D)ᶜ).commutant = M D

structure Estimates (x : H) (M : Set ℂ → VonNeumannAlgebra H) (K b ε : ℝ) : Prop where
  ordinary : ∀ {A B}, IsOpen A → IsOpen B → Gap K b A B → Ordinary x (M A) (M B) ε
  comparison : ∀ {A B C X Z W₀ W₁}, IsOpen A → IsOpen B → IsOpen C →
    DualAt M B → DualAt M C → Aperture K b A X Z W₀ W₁ →
    B ⊆ X ∪ W₁ ∪ W₀ → X ∪ W₁ ∪ W₀ ⊆ closure B →
    C ⊆ X ∪ Z → X ∪ Z ⊆ closure C →
    Comparison x (M A) (M B) (M C) (ε + ε)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {hV : (V : Filter Index) ≤ Light.mesh U}
    {ht : Tendsto t U atTop} {K b ε : ℝ}

local notation "H₀" => Light.Plane.Hilbert hν hV ht
local notation "J₀" => realize hν hV ht
local notation "N₀" => localNet hν hV ht

theorem Screened.estimates {x : H₀} {M : Set ℂ → VonNeumannAlgebra H₀}
    (h : Screened J₀ t U x K b ε) (hx : ‖x‖ = 1) (hb : 0 < b)
    (he : Lower.Surface.ExteriorTest hν hV ht)
    (hg : ∀ {D}, IsOpen D → M D = N₀ D) : Estimates x M K b ε := by
  obtain ⟨v,hv,hn,hf⟩ := h
  constructor
  · intro A B hA hB hgap
    rw [hg hA,hg hB]
    have hd := he.apart hB (hgap.disjoint hb)
    refine Ordinary.limit hx hv hn hd ?_
    filter_upwards [hf] with m hm
    obtain ⟨F,hF,hk⟩ := hm
    exact hgap.ordinary hb hV (local_zone he hA) (local_zone he hB) (hn m) hF hd hk
  intro A B C X Z W₀ W₁ hA hB hC hdB hdC ha hi ho hi' ho'
  rw [hg hA,hg hB,hg hC]
  rw [DualAt,hg hB,hg isClosed_closure.isOpen_compl] at hdB
  rw [DualAt,hg hC,hg isClosed_closure.isOpen_compl] at hdC
  have hba := he.apart hA (ha.aq.symm.mono_left hi)
  have hx' : Disjoint A X := ha.aq.mono_right
    (Set.subset_union_left.trans Set.subset_union_left)
  have hca := he.apart hA ((Set.disjoint_union_right.mpr ⟨hx',ha.az⟩).symm.mono_left hi')
  refine Comparison.limit hx hv hn hba hca ?_
  filter_upwards [hf] with m hm
  obtain ⟨F,hF,hk⟩ := hm
  exact ha.comparison hV (local_zone he hA) (matches_zone he hB hdB hi ho)
    (matches_zone he hC hdC hi' ho') (hn m) hF hba hca hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
