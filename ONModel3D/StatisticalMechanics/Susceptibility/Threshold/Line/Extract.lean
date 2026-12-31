module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Anchor
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Combination
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap.Uniform
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Mesh

/-! Extraction at the last large record. The reference and residual use
the same critical state, subsequence of radii, primary law and ultrafilter.
The gap is taken only after identifying the primary law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter QuantumFieldTheory.SpinField Synchronous
open Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {N J : ℕ → ℕ}
    {U : ℕ → Reading} {s : Rate} {ρ τ K : ℝ}

theorem extract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop)
    (ha : Orbit.Approaches (Orbit.mesh_law ν S f N hN) J (primaryLaws ν S f))
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 95/32) (he : (2:ℝ)^ρ = s.B*s.q)
    (ht : 0 < τ) (ht' : τ < 3)
    (hu : ∀ᶠ j in atTop, Good ν (2^s.t*N j) K (U j))
    (hpos : ∀ᶠ j in atTop, Positive (U j))
    (href : ∀ (i k : ℕ → ℕ) (p : Ultrafilter ℕ), (p : Filter ℕ) ≤ atTop →
      Tendsto i atTop atTop → Tendsto k atTop atTop → (∀ j, k j ≤ J (i j)) →
      ∃ r M, Compact.Input ν p (Projection.mesh (N ∘ i) k) r (U ∘ i) τ M) :
    Gap.Extracts (grid ν N U) s J (test ν N s) := by
  intro i k V W b hi hk hj hv hc hn _ _ hb
  obtain ⟨v,hv',Q,hQ,h⟩ := Orbit.mesh_extract hν hS hf hN hLate ha hi hk
    (.of_forall fun j => (hj j).2)
  have hi' := hi.comp hv'.tendsto_atTop
  have hk' := hk.comp hv'.tendsto_atTop
  have hn' (j) : ‖(grid ν N U ((i ∘ v) j)).P ((k ∘ v) j) ((W ∘ v) j)‖ = 1 := hn (v j)
  obtain ⟨X,hw,hx,hX⟩ := controlled (V := V ∘ v) (W := W ∘ v) hν hρ hr he hLate
    hi' hk' (fun j => (hj (v j)).1) (fun j => hv (v j)) hu (fun j => hc (v j)) hn'
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r,M,hU⟩ := href _ _ p hp hi' hk' (fun j => (hj (v j)).2)
  have hs := (hi'.mono_left hp).eventually hu
  have hs' := hs.mono fun _ h => h.scalar
  have hm := hs.mono fun _ h => h.mean
  have hpos' := (hi'.mono_left hp).eventually hpos
  have hb' : Ratios (grid ν N U) (i ∘ v) (k ∘ v) b :=
    fun m => (hb m).comp hv'.tendsto_atTop
  have hd := ratio_eq hν hS hf hQ h hp ht ht' hU hs' hm hpos' hk' hb'
  obtain ⟨_,w,hw',hw''⟩ := anchor hν hS hf hQ h hp ht ht' hU hs' hm hpos'
    (primary_system hν hS hf hQ).geometry
  have hx' := hx.filter_mono hp
  obtain ⟨q,c,z,a,l,hq,hz⟩ := signed hν hS hf hQ h hp hk' (.of_forall hw) hn'
    (hX _ hp) (hx'.mono fun _ h => h.1) (hx'.mono fun _ h => h.2) hd hw' hw''
  exact ⟨v,q,c,z,a,l,hv',hq,hz⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
