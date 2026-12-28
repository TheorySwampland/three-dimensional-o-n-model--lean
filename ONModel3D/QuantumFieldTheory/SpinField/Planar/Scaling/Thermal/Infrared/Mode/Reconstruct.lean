module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnetic

/-! Realize a low magnetic mode on a single heated diagonal. The same
four-arm experiments supply the exchange and clipping estimates, and
the two-source measurements give the coordinates and exterior records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Critical.Interaction Filter Magnify
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S z : ℕ → ℝ}
  {e a N T C M Δ γ K B η α D : ℝ} {n : ℕ}
  {P : FieldLaw 2} {E : FieldLaw 2 → ℝ}

theorem Holds.realize (h : Holds L G H A r S z e a N T) (ha : 0 < a) (hT : 0 < T)
    (hc : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C) (hM : 0 < M)
    (hk : Rate L S Δ K n) (hK : 1 ≤ K) (hΔ : 0 ≤ Δ)
    (hH : H.Inside) (hA : A.Outside) (hS : Tendsto S atTop atTop)
    (hr : ∀ i, 1 ≤ r i) (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0))
    (hz : ∀ i, 0 < z i)
    (hb : ∀ j : ℕ, ∀ b : ℝ, ((2:ℝ)^j)^(e+γ) < b →
      ∀ᶠ i in atTop, back L G H r S z j i < b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Exchange Δ (doubled L G H r S z ∘ φ)
        (fun j => back L G H r S z j ∘ φ) (fun j => full L G H r S z j ∘ φ) ∧
      Magnetic (L ∘ φ) G H A (r ∘ φ) (S ∘ φ) (z ∘ φ) Δ e γ := by
  obtain ⟨x,v,hv,hx⟩ := h.select ha hT hc hC hH hA hS hr hs hz hb
  have ht := hv.tendsto_atTop
  obtain ⟨w,hw,hy⟩ := (h.comp ht).records (x := x) ha
    (ht.eventually (hc.mono fun _ hi => hi.mesh)) hH (hS.comp ht)
    (fun i => hr (v i)) (hs.comp ht) hx
  let φ := v ∘ w
  have hφ := (hv.comp hw).tendsto_atTop
  have hx' : Tendsto (measured (L ∘ φ) G H A (r ∘ φ) (S ∘ φ) (z ∘ φ) 1) atTop (𝓝 x) :=
    hx.comp hw.tendsto_atTop
  have hu := hk.comp hφ
  have h₁ := hφ.eventually hc
  have h₂ := hS.comp hφ
  have h₃ := hs.comp hφ
  have he := hu.exchange (p := e+γ) (G := G) hK hΔ h₁ hC hM hH h₂
    (fun i => hr (φ i)) h₃ (fun i => hz (φ i))
    (fun j b hj => hφ.eventually (hb j b hj))
  refine ⟨φ,hv.comp hw,he,ℝ,inferInstance,inferInstance,band e γ,fun j => power e j*x,
    (h.comp hφ).coordinates ha hT hA h₂ hx' γ,?_⟩
  simp only [show power e 0*x = x by simp [power]]
  refine ⟨fun j => ⟨hu.highEvent hK h₁ hM G hH h₂ (fun i => hr (φ i)) h₃
    (fun i => hz (φ i)) j,hy j⟩,hx',?_⟩
  exact (h.comp hφ).double ha hx'

theorem reconstruct (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (ho : Reheat.Orbit P G η) (hH : H.Inside) (hA : A.Outside)
    (hα : 0 < α) (hγ : 0 < γ)
    (hR : ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ →
      ∃ a > (0:ℝ), Radial Q H A Δ (E Q) α a 1 D)
    (hB : 0 ≤ B) (hr : Reflection L G H A B) (hp : Rank L P G E H A γ)
    (hK : 1 ≤ K) (hk : Cutoff L P G K n)
    (hC : 0 < C) (hM : 0 < M) (hc : ∀ᶠ i in atTop, Ready (L i) C M) :
    Reconstruction L P G E H A γ := by
  intro Q hQ Δ hΔ r S z hS hq hr' hs hz
  have hδ := (ho.cluster_strict hQ).2.dimension (ho.power hQ hΔ)
  obtain ⟨a,ha,hh⟩ := hR Q hQ Δ hΔ
  obtain ⟨N,_,T,hT,hf⟩ := references ho hS hq hΔ hl hh hα ha hB hr
  obtain ⟨f,hu,hv⟩ := schedule hf (hp Q hQ r S hS hq hr' hs)
  obtain ⟨g,hg,hg'⟩ := hk Q hQ Δ hΔ S hS hq
  refine ⟨fun i n => f i n ∧ g i n,fun i => (hu i).and (hg i),?_⟩
  intro v hv' ht hb
  have he := (hv v (fun i => (hv' i).1)).holds hγ ha hT hz hb
  exact he.realize ha hT (ht.eventually hc) hC hM (hg' v (fun i => (hv' i).2) ht)
    hK (by linarith only [hδ.1]) hH hA hS hr' hs hz hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
