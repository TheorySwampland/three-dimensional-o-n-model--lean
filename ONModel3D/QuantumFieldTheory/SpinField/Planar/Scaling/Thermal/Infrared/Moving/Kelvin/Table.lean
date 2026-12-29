module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Probed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy

/-! On each fixed layer, the ordinary and signed measurements use the
same free law, source, spacing and component unit, along the very same
subsequence of the original thermal rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress (magneticExtension)
open Uniqueness.Rank.Radial Angular
open Angular.Response (domain cost)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Dose.Neutral.Dipole (vacuum)
open Correlation (tick)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
    {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
    {Y μ : FieldLaw 2} {J p C M E η c A α B : ℝ} {n m : ℕ} {φ : ℕ → ℕ}
    {v : ℕ → Dose.Leg.Magnetic (Reheat.componentKernel Y) Δ}

def table (L : ℕ → Infrared.Row) (G : ℝ → ℝ) (H : Dipole) (r w : ℕ → ℝ)
    (Δ : ℝ) (a z : ℕ → Spacing) (j : ℕ) (φ : ℕ → ℕ) : Response.Data ℕ where
  probe i := Response.probe Δ unit (scaledMesh (beat j) (a (φ i)))
    (amplitude (scaledUnit Δ (beat j) (z (φ i))))
  mean i := Lattice.scalar (L (φ i)).state
  read i := pairer (L (φ i)).state (source L G H r w (φ i))
  pair i := Copy.pair (L (φ i)).state (source L G H r w (φ i))

theorem scales (h : Reheat.Realization S b a z Y) (ha : ∀ i, (L i).state = StatisticalMechanics.PhaseDiagram.XY.freeState (b i))
    (hg : Reheat.Growth η c A) (hη : 0 < η) (hc : 0 < c) (hA : 0 < A) :
    ∃ α B : ℝ, 0 < α ∧ α < 3/2 ∧ 0 < B ∧ ∀ᶠ i in atTop,
      Mean.Scaled (L i).state α B (a i) (amplitude (z i)) := by
  obtain ⟨α,B,hl,hu,hB,he⟩ := Kernel.scaled h hg hη hc hA
  refine ⟨α,B,hl,hu,hB,?_⟩
  filter_upwards [he] with i hi x y hxy
  rw [ha,← sq,← neg_sub (Stress.Shear.Net.Quadrature.tile (a i) y)
    (Stress.Shear.Net.Quadrature.tile (a i) x),(Length.Return.Active.band (b i)).twoPoint_neg]
  exact hi x y hxy

theorem source_of_scaled (hS : IsRawField S) (h : Reheat.Realization S b a z Y)
    (hs : Scales Y Δ) (g : Chart μ (Reheat.componentKernel Y) Δ)
    (ha : Aligned L b a u) (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C)
    (hG : ∀ t, 0 < t → 0 < G t) (hH : H.Admissible)
    (hφ : StrictMono φ) (hr : Expansion.Represents g.image (form hS Δ a z L G H r w) φ v)
    (hi : Wedge.Inverse (magneticExtension (Reheat.componentKernel Y)) Δ J p (v 0) tick v)
    (hK : Dose.Leg.Geometry (Reheat.componentKernel Y) Δ) (j : ℕ)
    (hl : 0 < α) (hu : α < 3/2) (hB : 0 < B) (he : ∀ᶠ i in atTop,
      Mean.Scaled (L i).state α B (scaledMesh (beat j) (a i))
        (amplitude (scaledUnit Δ (beat j) (z i)))) :
    Response.Source atTop (table L G H r w Δ a z j φ) (v j) := by
  let mesh := scaledMesh (beat j) ∘ a
  let gain := amplitude ∘ scaledUnit Δ (beat j) ∘ z
  let law := fun i => (L i).state
  let read := fun i => pairer (law i) (source L G H r w i)
  have hj := Moving.scale h hS hs (beat j)
  have hf := hφ.tendsto_atTop
  refine ⟨fun i => Copy.split _ _,?_,?_,?_⟩
  · filter_upwards [hf.eventually ht.ready] with i hn T hT
    have hp := zero_lt_one.trans_le (ht.inner (φ i))
    exact Copy.sign hn.nonneg hH hp (hG _ hp).le (ht.positive _).le hT
  · intro D hD hd k q
    have hs' : ∀ᶠ i in atTop, Length.Return.Active (law (φ i)) ∧
        Mean.Scaled (law (φ i)) α B (mesh (φ i)) (gain (φ i)) := by
      filter_upwards [hf.eventually he] with i hh
      refine ⟨?_,hh⟩
      rw [show law (φ i) = _ from ha.state _]
      exact Length.Return.Active.band _
    refine Mean.strong (r := mesh ∘ φ) (c := gain ∘ φ) (v := law ∘ φ)
      hK hl hu hB.le hs' hD hd q ?_
    intro x hx
    refine ((Kernel.reading_limit (Δ := Δ) hj hS q hx).comp hf).congr fun i => ?_
    simp only [Function.comp_apply,law,ha.state,mesh,gain,amplitude]
  intro D hD hd k q
  refine probed (a := mesh ∘ φ) (b := gain ∘ φ) hK (hj.fine.comp hf) (read ∘ φ) q hD hd ?_ ?_
    (fun _ htest => smear_limit hS h hs g ha hb ht hC hφ hr hi hK j q htest)
  · obtain ⟨V,hV,hv⟩ := Mean.mass_bound hD hd Δ
    let X i := Response.probe Δ unit (mesh i) (gain i)
    have hX : ∀ᶠ i in atTop, Mean.Bound (law i) D α B V (gain i) (X i) :=
      he.mono fun _ hh => hh.probe_bound hd hl hB.le hV hv
    obtain ⟨R,hR⟩ := Mean.price ha ht hC (j+2) hD hl hu hX
      (covered_probe h.fine j Δ gain hD hd) q
    exact ⟨R,hf.eventually hR⟩
  intro U hU hd'
  let X i := Mean.bare (mesh i) (gain i)
  have hX : ∀ᶠ i in atTop, Mean.Bound (law i) U α B 1 (gain i) (X i) :=
    he.mono fun _ hh => hh.bare_bound U
  obtain ⟨R,hR⟩ := Mean.price ha ht hC (j+2) hU hl hu hX (covered_tile h.fine j hU hd') q
  refine ⟨R,?_⟩
  filter_upwards [hf.eventually hR] with i hh
  simpa only [X,Mean.bare_eq] using! hh

theorem measured (hS : IsRawField S) (h : Reheat.Realization S b a z Y)
    (hs : Scales Y Δ) (g : Chart μ (Reheat.componentKernel Y) Δ)
    (ha : Aligned L b a u) (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C)
    (hG : ∀ t, 0 < t → 0 < G t) (hH : H.Admissible)
    (hφ : StrictMono φ) (hr : Expansion.Represents g.image (form hS Δ a z L G H r w) φ v)
    (hi : Wedge.Inverse (magneticExtension (Reheat.componentKernel Y)) Δ J p (v 0) tick v)
    (hK : Dose.Leg.Geometry (Reheat.componentKernel Y) Δ)
    (hg : Reheat.Growth η c A) (hη : 0 < η) (hc : 0 < c) (hA : 0 < A) (j : ℕ) :
    Response.Source atTop (table L G H r w Δ a z j φ) (v j) := by
  obtain ⟨_,_,hl,hu,hB,he⟩ := scales (Moving.scale h hS hs (beat j)) ha.state hg hη hc hA
  exact source_of_scaled hS h hs g ha hb ht hC hG hH hφ hr hi hK j hl hu hB he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
