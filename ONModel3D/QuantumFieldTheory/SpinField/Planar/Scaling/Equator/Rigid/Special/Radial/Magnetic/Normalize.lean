module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Clips

/-! The single-letter plane law on projected magnetic words normalizes a conserved local current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Probe (Letter Traces)
open Planar.Recovery.Plane (space vacuum project vacuum_ae Realization)
open Planar.Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian.Charge.Truncation (clip clip_eq abs_clip abs_clip_le continuous_clip)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {n : ℕ} {T : Traces hm} {L : Fin n → Letter} {s : Fin n → ℝ} {u v : space Q}

open UniqueCFT.Geometry.Wedge (Motion)
open Passage (PlaneLaw)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {L₀ : Motion H}
    (J : space Q →ₗᵢ[ℂ] H) {heat : ℝ → H →L[ℂ] H}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {U : Ultrafilter ℕ}
    {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

local notation "P" => fun d : ℝ => translation hν hS ha hl (Pi.single 0 d)

include r hn hu hv ht he hp hQ

theorem normalized (T : Traces hm) (hJ : ∀ d : ℝ, 0 < d → ∀ x : space Q,
      J (P d x) = heat d (J x)) (hΩ : J (vacuum Q) = Ω) (hV : ∀ d, 0 < d → heat d Ω = Ω)
    (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)) (hc : Clock (time R) heat)
    (hd : g.Conserved hR hT) (hg : g.Local net) (hreal : g.Real) (ho : g.order = 3)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hO : Regions R net Ω A B) (d : Dilation g A Ω L₀ 2)
    (hlocal : ∀ b, ∃ r > 0, LocalTrace J T A b r)
    (hlaw : ∀ b, ∃ r > 0, PlaneLaw g J.toContinuousLinearMap (actor J T b) {x | Positive T x} r) :
    g.Normalized hR hT hc Ω A B (Set.range J) := by
  refine Passage.normalized hR hT hc hreal ho hsym hV d hO.mono (Set.mem_range.mpr ⟨_,hΩ⟩)
    (actor_mem J hν hS ha hl hJ T) ?_ (actor_words J hν hS ha hl hn hp hQ hJ hΩ hV T)
  intro q hq b
  obtain ⟨r₁,h₁,hL⟩ := hlocal b
  obtain ⟨r₂,_,hW⟩ := hlaw b
  have hmax := h₁.trans_le (le_max_left r₁ r₂)
  have hL' : LocalTrace J T A b (max r₁ r₂) := by
    intro c hc'
    obtain ⟨X,hX,hsa,h⟩ := hL c hc'
    exact ⟨X,hO.mono h₁ (le_max_left _ _) hX,hsa,h⟩
  refine Passage.responds g hR hT J.toContinuousLinearMap (actor J T b)
    hc hd hg hreal ho hO hsym (positive_total hν hS hp hQ T hn) ?_ hmax
    (fun w hw => hW w ((le_max_right _ _).trans hw)) ?_ hq
  · intro e he'
    obtain ⟨F,hF⟩ := act_map r hν hS ha hl hn hu hv ht he hp hQ T b he'
    refine ⟨J.toContinuousLinearMap.comp F,fun x => ?_⟩
    change J (F x) = actor J T b (heat e (J x))
    rw [hF,← hJ e he',actor_apply]
  · rintro e he' f hf x ⟨n,L,s,hx,_,hxs⟩ y ⟨m,K,t,hy,_,hyt⟩
    change Passage.Clips _ _ (heat e (J x)) (heat f (J y)) _ _
    simp only [LinearIsometry.coe_toContinuousLinearMap,← hJ e he',← hJ f hf]
    exact clips J hΩ hR hO hν hS hp hQ hmax hL'
      (Reads.shift hν hS ha hl hn hp hQ hxs (fun i => (hx i).le) he')
      (Reads.shift hν hS ha hl hn hp hQ hyt (fun i => (hy i).le) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
