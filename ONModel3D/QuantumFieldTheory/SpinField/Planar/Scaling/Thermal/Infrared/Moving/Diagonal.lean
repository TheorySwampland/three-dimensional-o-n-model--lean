module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Clipping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization

/-! Retain the actual heated diagonal, the low-mass window
and every backward price in one shrinking experiment. Only a finite
prefix is dropped to make all physical radii positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Filter MeasureTheory NonGaussian
open Reheat (AxisLimit Growth)
open Magnify (Ready)
open Wedge (Recovers Observation)
open Expansion (Trial)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
    {η c C K M D Δ E : ℝ} {G : ℝ → ℝ} {n : ℕ} {H : Dipole}

theorem diagonal (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hp : ∀ r, 0 < r → 0 < G r)
    (hH : H.Inside) (hM : 0 < M) (hK : 1 ≤ K)
    (ha : ∀ᶠ i in atTop, Ready (h.lattice hS i) D M)
    (hw : ∀ (v : ℕ → ℕ) (r s z : ℕ → ℝ) (hs : ∀ i, 0 < s i),
      Reheat.Diagonal hS h hs G v Y →
      Trial (h.lattice hS ∘ v) G H r s z Δ E D M K n →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Observation (h.lattice hS ∘ v ∘ φ) G H Y Δ E (r ∘ φ) (s ∘ φ) (z ∘ φ)) :
    Recovers (h.lattice hS) P G H Y Δ E K n := by
  intro r s z hs hy hh
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually_gt_atTop (0:ℝ))
  let ψ : ℕ → ℕ := fun i => i+N
  have hψ : StrictMono ψ := fun _ _ hi => Nat.add_lt_add_right hi N
  have ht := hψ.tendsto_atTop
  have hs' : ∀ i, 0 < (s ∘ ψ) i := fun i => hN _ (Nat.le_add_left N i)
  obtain ⟨good,hgood,hd⟩ := Reheat.zoom_diagonal hS h hT hq hz hl hg hη hc hp hs' (hy.1.comp ht)
  refine ⟨fun i => good (i-N),fun i => hgood _,?_⟩
  intro v hv _ ht' hb
  have hd' := hd (v ∘ ψ) (fun i => by simpa [ψ] using hv (i+N))
  have he : Trial (h.lattice hS ∘ v ∘ ψ) G H (r ∘ ψ) (s ∘ ψ) (z ∘ ψ) Δ E D M K n :=
    ⟨ht'.comp ht,hd'.cofinal.eventually ha,hs.comp ht,fun _ => hh.inner _,hh.support.comp ht,
      fun _ => hh.positive _,hH,hM,hK,fun j b hh => ht.eventually (hb j b hh)⟩
  obtain ⟨φ,hφ,hx⟩ := hw (v ∘ ψ) (r ∘ ψ) (s ∘ ψ) (z ∘ ψ) hs' hd' he
  exact ⟨ψ ∘ φ,hψ.comp hφ,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
