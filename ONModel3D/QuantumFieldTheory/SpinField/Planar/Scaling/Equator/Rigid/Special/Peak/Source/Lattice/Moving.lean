module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Fold

/-! In each compact chart the three-variable cell integrand
converges with its arguments. At a zero of the sensor window only
the outer coefficient is used, so no contact value is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open NonGaussian Stress.Fixed
open Diagonal (active_radius)

structure Prepared (u : Ultrafilter ℕ) (F : ℕ → Frame) (w : ℕ → Window) : Prop where
  fine : Tendsto (fun i => (F i).t) u atTop
  close : Tendsto (fun i => (w i).a) u (𝓝[>] 0)
  far : Tendsto (fun i => (w i).L) u atTop
  free : ∀ᶠ i in u, IsFreeBoundaryState betaChi (F i).ν
  width : ∀ᶠ i in u, 0 < (F i).ρ
  bounded : ∀ᶠ i in u, IsBoundedObservable (F i).A
  source : ∀ᶠ i in u, 0 < (w i).f

def Separated (u : Ultrafilter ℕ) (P : LengthPair) (F : ℕ → Frame)
    (w : ℕ → Window) (a τ σ : ℕ → ℝ) (t s h : ℝ) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : Point 2, h < ‖atPoint s x‖ → ∀ y ≠ 0,
    ∀ (p : ℕ → ℝ) (v : ℕ → Point 2) (z : ℕ → Site),
      Tendsto p u (𝓝[Icc 0 1] r) → Tendsto v u (𝓝 x) →
      Tendsto (fun i => (F i).position (z i)) u (𝓝 y) →
      Tendsto (fun i => drive (F i) (w i) (τ i) (σ i) h (v i) (p i) (z i) / a i ^ 2)
        u (𝓝 (carried P t s x r (Diagonal.probe h (atPoint s x)) y))

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h : ℝ}

theorem Prepared.measured (hF : Prepared u F w) (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s)
    (H : WindowBound n) (hh : 0 < h) (hd : h ≤ H.δ) (a τ : ℕ → ℝ) (ε : ℝ) :
    ∀ᶠ i in u, Measurable (body (F i) (w i) (a i) (τ i) (σ i) ε n h) := by
  filter_upwards [hF.free, hF.width, hF.bounded, hF.source, hs.eventually_const_lt hp]
    with i hν hρ hA hf hs'
  exact body_measurable hν hρ hA hf hs' H hh hd _ _ _

theorem Separated.varying (hd : Separated u P F w a τ σ t s h) (hF : Prepared u F w)
    (ht : Tendsto τ u (𝓝 t)) (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s)
    (hε : 0 < ε) (H : WindowBound n) (hh : h < H.δ) (K L : Set (Point 2)) :
    Varying u ((Icc (0 : ℝ) 1 ×ˢ K) ×ˢ L)
      (fun i => body (F i) (w i) (a i) (τ i) (σ i) ε n h) (continuum P t s ε n h) := by
  rintro ⟨⟨r, x⟩, y⟩ ⟨⟨hr, _⟩, _⟩ p hy
  rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq] at hy
  have h₁ := tendsto_fst.comp (tendsto_fst.comp hy)
  have h₂ := (tendsto_nhdsWithin_iff.mp (tendsto_snd.comp (tendsto_fst.comp hy))).1
  have h₃ := (tendsto_nhdsWithin_iff.mp (tendsto_snd.comp hy)).1
  have h₀ := (tendsto_nhdsWithin_iff.mp h₁).1
  by_cases hv : h < ‖atPoint s x‖
  · exact (outer_limit ht hs h₂ h₀ hp hr.1 n).mul
      (entry_limit ht hs h₂ h₀ (position_limit hF.fine h₃) hp hε hF.close hF.far
        (fun he => hd _ hr _ hv _ he _ _ _ h₁ h₂ (position_limit hF.fine h₃)))
  have hv' : ‖atPoint s x‖ < H.δ := (not_lt.mp hv).trans_lt hh
  have hz (q : Point 2) (hq : ‖q‖ < H.δ) : Cap.window n q = 0 :=
    Classical.byContradiction fun he => hq.not_ge (active_radius H he).1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(coordinate_limit hs h₂).norm.eventually_lt_const hv'] with i hi
  change ‖atPoint (σ i) (p i).1.2‖ < H.δ at hi
  simp only [body, continuum, outer, hz _ hv', hz _ hi, zero_mul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
