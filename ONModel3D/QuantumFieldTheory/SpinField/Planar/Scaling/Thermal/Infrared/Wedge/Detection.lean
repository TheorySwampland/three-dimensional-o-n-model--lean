module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Back
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Lower

/-! Detection on the original heated rows from a magnetic inverse
orbit. A fixed exterior record at each radius suffices. The four-arm
bounds and the worst doubled wall are retained on the same mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Dose.Leg
open Dose.Neutral (MatrixElement wedge)
open Dose.Leg.Insert (evenForm oddForm buffer)
open Dose.Neutral.Angular (step)
open scoped Topology InnerProductSpace

open Channel (bottom)
open Reheat (componentKernel)
open Stress.Fusion.Odd (Full)
open Correlation (interior outer)
open Magnify (Ready Cutoff Rate)

variable {S : LatticeFamily} {Q P : FieldLaw 2} {Δ p J : ℝ}
    {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r R z : ℕ → ℝ}
    {W C M K : ℝ} {n : ℕ}

/-- Record the original measurement before identifying the
source's energy. The clipping tests keep the same exterior sign. -/
def Observation (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (Q : FieldLaw 2)
    (Δ p : ℝ) (r R z : ℕ → ℝ) : Prop :=
  let A := componentKernel Q
  ∃ h : Dose.Leg.Geometry A Δ, ∃ x J t u, Source h (bottom A Δ) p x J t u ∧
    Tendsto (measured L G H Correlation.outer r R z 1) atTop (𝓝 (window A Δ x)) ∧
    Tendsto (measured L G H Correlation.outer r R z 2) atTop
      (𝓝 (window A Δ (flow (magneticExtension A) Δ (1/2) x))) ∧
    ∀ j : ℕ, ∀ (δ : ℝ) (hδ : 0 < δ), Record (Row.state ∘ L) (layer L G H r R z j 1)
      (fun i => score (layer L G H r R z j 64 i) hδ) x

def Recovers (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ) (H : Dipole)
    (Q : FieldLaw 2) (Δ p K : ℝ) (n : ℕ) : Prop :=
  ∀ r R z : ℕ → ℝ, Tendsto R atTop atTop → HasFieldLimit atTop (zoom P G ∘ R) Q →
    Shrinks (wallCost L G H) p r R z →
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ k in atTop, good i k) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Tendsto v atTop atTop →
        Rate (L ∘ v) R Δ K n →
        (∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^p < b →
          ∀ᶠ i in atTop, back (L ∘ v) G H r R z j i < b) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Observation (L ∘ v ∘ φ) G H Q Δ p
          (r ∘ φ) (R ∘ φ) (z ∘ φ)

theorem Recovers.detect (hr : Recovers L P G H Q Δ p K n)
    (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (ht : Scales Q Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (componentKernel Q) Δ)
    (ho : Full (componentKernel Q) Δ) (hp : p ≤ bottom (componentKernel Q) Δ + 1/1000)
    (hcl : Q ∈ cluster P G) (hf : HasFieldLimit atTop (fun i => (L i).field) P)
    (hH : H.Inside) (hm : Initial L G H W)
    (hC : 0 < C) (hM : 0 < M) (he : ∀ᶠ i in atTop, Ready (L i) C M)
    (hK : 1 ≤ K) (hk : Cutoff L P G K n) :
    Continuity.Detects P G (wallCost L G H) H Correlation.outer Q
      (bottom (componentKernel Q) Δ) p := by
  intro r R z hR hq hx
  obtain ⟨f,hf',h₁⟩ := hr r R z hR hq hx
  obtain ⟨g,hg,h₂⟩ := hk Q hcl Δ ht R hR hq
  obtain ⟨v,hv,hd⟩ := hm.diagonal hf Correlation.outer hR hx
    (good := fun i k => f i k ∧ g i k) (fun i => (hf' i).and (hg i))
  have ha := h₂ v (fun i => (hv i).2) hd.large
  obtain ⟨φ,hφ,h,x,J,t,u,hs,hw,hw',hy⟩ :=
    h₁ v (fun i => (hv i).1) hd.large ha hd.back
  have hφ' := hφ.tendsto_atTop
  obtain ⟨hz,hz'⟩ := hs.value hS hQ ht hl hu hc ho hp
  rw [hz'] at hw'
  refine ⟨φ,1,window _ _ x,hφ,one_pos,?_,?_,fun hd' => ?_⟩
  · simpa only [measured,Function.comp_def,one_mul,sub_sub_cancel,sub_zero,mul_one]
      using hw.sub (hd.here.comp hφ')
  · simpa only [measured,Function.comp_def,sub_sub_cancel,sub_zero,mul_one]
      using hw'.sub (hd.twice.comp hφ')
  have hgap := hp.trans_lt ((Channel.bounds hS hQ ht hl hu hc).2.trans_le (min_le_left _ _))
  have hb := fun j b hj => hφ'.eventually (hd.back j b hj)
  have hv' := (hd.large.comp hφ').eventually he
  have hz₀ (i) := hx.positive (φ i)
  have hex : Exterior (L ∘ v ∘ φ) G H (r ∘ φ) (R ∘ φ) (z ∘ φ) Δ x := fun j =>
    ⟨(ha.comp hφ').highEvent hK hv' hM G hH (hR.comp hφ') (fun i => hx.inner (φ i))
      (hx.support.comp hφ') hz₀ j,hy j⟩
  have hm' := (ha.comp hφ').exchange (p := p) (G := G) hK (by linarith only [hl])
    hv' hC hM hH (hR.comp hφ') (fun i => hx.inner (φ i)) (hx.support.comp hφ') hz₀ hb
  have hh := hm'.vanish hgap
    (fun i => mul_nonneg (hz₀ i).le ((L (v (φ i))).cost_nonneg ..))
    (fun j i => mul_nonneg (hz₀ i).le ((L (v (φ i))).cost_nonneg ..))
    hb (hex.vanish (hz hd') (hR.comp hφ') hz₀ hgap hb)
  simpa only [doubled,Function.comp_def,sub_sub_cancel,sub_zero] using hh.sub (hd.worst.comp hφ')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
