module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Isolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Steps

/-! # Exponential decay for a strip with a full empty band -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open Word (incidentSites)
open scoped Topology Matrix.Norms.L2Operator


open Inner.Family (positions position_inside)
open Plate (Gaps)

/-- At zero displacement the two oblique experiments return the same
physical readings that enter the eight reflected coefficient sums. -/
private theorem origin {m n L R : ℕ} {j : Fin 2} {a : Sweep.Site} {M : Marks n}
    (hp : Facing j L R a M.X.s M.Y.s) (hL : 100*m < L)
    (hX : M.X.bar = false) (hY : M.Y.bar = false)
    (b : Fin 7 → ℤ) (z : ℤ) (hb : Inside m b) (hz : z.natAbs ≤ 100*m) :
    M.moved L a j (positions b z) 0 0 =
      Chess.response (Word.pair (4*L-1) (4*L-1) L n a M.X.M M.Y.M) b z := by
  have h₀ : 0 < L := by omega
  have hu (i : Fin 8) : |(Fin.cons z b : Fin 8 → ℤ) i| ≤ 100*(m:ℤ) := by
    have hh := position_inside hb hz (Chess.slot i)
    simp only [positions,Function.comp_apply,Equiv.symm_apply_apply] at hh
    rw [← Int.natCast_natAbs]
    omega
  rw [Marks.moved, M.events_zero]
  symm
  rcases hp with hp | hp
  · exact M.response_eq_average hL a b z hu hX hY (hp.inside h₀ Finset.subset_union_left)
      (hp.inside h₀ Finset.subset_union_right)
  · exact M.response_eq_average hL a b z hu hX hY (hp.inside h₀ Finset.subset_union_right)
      (hp.inside h₀ Finset.subset_union_left)

/-- Analytic time sampling of the one moving mark. Its reflected companions
keep their displacements. The two angular shifts protect the time gap. -/
private theorem ordinary {m n L R S : ℕ} {a : Sweep.Site} {M : Marks n} {j : Fin 2}
    (hp : Facing j L R a M.X.s M.Y.s) (hR : 2 ≤ R) (hL : 64*R ≤ L) {a₀ : ℝ}
    (hc : Plate.Budget n (2*m) (markerPeriod L) (markerPeriod L) (markerPeriod L) a₀ m)
    (hg : Gaps (100*m) 2 (2*m) (S*m) (S*m) fraction) (hlen : 4*(S*m) ≤ R)
    {b : Fin 7 → ℤ} (hb : Inside m b) {v w : ℤ} (hv : 200*(m:ℤ) + |v| + |w| ≤ R)
    (hd : ∀ i : Mark, i ≠ (Chess.slot 0,false) →
      let E := M.events L a j (positions b 0) v w
      let d := (E i).time - (E (Chess.slot 0,false)).time
      2*((S*m:ℕ):ℤ) ≤ |d| ∧ |d|+2*((S*m:ℕ):ℤ) ≤ (markerPeriod L).val) :
    Samples (100*m) (Real.exp m) fraction
      (fun z => M.moved L a j (positions b z) v w) := by
  have h₀ := abs_nonneg v
  have h₁ := abs_nonneg w
  have hv' : |v| ≤ R := by omega
  have hw' : |w| ≤ R := by omega
  have hT : 4*(S*m) ≤ (markerPeriod L).val := by rw [markerPeriod_val (by omega)]; omega
  have hu (i) : 2*|positions b 0 i| ≤ (R:ℤ) := by
    have := position_inside hb (j := 0) (by simp) i
    rw [← Int.natCast_natAbs]
    omega
  have ht := M.events_cell (j := j) (a := a) hL hR hv' hw' hu
  obtain ⟨hi,hs⟩ := Marks.separated (M := M) hp hR hL _ (dt j v w) (dx j v w)
    (Marks.dx_le hv' hw') ht
  have hh := hc.ordinary hg hT (M.events L a j (positions b 0) v w)
    (Chess.slot 0,false) true hi hs hd
  refine Eq.mp (congrArg (Samples (100*m) (Real.exp m) fraction) ?_) hh
  funext z
  dsimp only [Marks.moved]
  rw [M.events_position L a j b v w z]
  simp only [ite_true]

/-- A single isolation stride gives simultaneous exponential decay for
the reflected angular cubes at any fixed aspect ratio. -/
theorem estimate : Estimate := by
  classical
  obtain ⟨S,J,hs,hJ,h⟩ := Plate.parameters 1 (by decide)
  refine estimate_of_sample J hJ ?_
  intro L R r m n hm₀ hm hr hJr hrR hL hL₀ a₀ hc hw j a M hp hX hY odd
  have hR : 2 ≤ R := by omega
  obtain ⟨hgp,hgt⟩ := h m r hm hJr
  have hgT : Gaps (100*m) 2 (2*m) (S*m) (S*m) fraction := by
    simpa only [Nat.cast_one,mul_one,fraction] using hgt
  obtain ⟨p,lo,hi,hgap⟩ := M.isolate a j hR hL (r := r) (by omega) hs hm
    (fun p lo hi => (hgp p lo hi).1)
  obtain ⟨hstep,hx,hy⟩ := hgp p lo hi
  obtain ⟨hlen,hfit⟩ := Plate.stride_room hs lo hstep
  have hmR := hfit 0 0 (by omega) (by omega)
  simp only [Nat.cast_zero,mul_zero,abs_zero,add_zero] at hmR
  have hu {b : Fin 7 → ℤ} {z : ℤ} (hb : Inside m b) (hz : z.natAbs ≤ 100*m)
      (i : Chess.Slot) : 2*|positions b z i| ≤ (r:ℤ) := by
    have := position_inside hb hz i
    rw [← Int.natCast_natAbs]
    omega
  let F := Word.pair (4*L-1) (4*L-1) L n a M.X.M M.Y.M
  let aux := fun (b : Fin 7 → ℤ) (k l z : ℤ) =>
    if Inside m b ∧ z.natAbs ≤ 100*m then
      M.moved L a j (positions b z) ((p:ℤ)*k) (4*(p:ℤ)*l)
    else Chess.response F b z
  refine Chess.small_bound odd m hm₀ F aux ?_ ?_ ?_ ?_
  · intro b
    funext z
    dsimp only [aux]
    by_cases hvalid : Inside m b ∧ z.natAbs ≤ 100*m
    · rw [ite_eq_left hvalid,mul_zero,mul_zero]
      exact origin (M := M) hp hL₀ hX hY b z hvalid.1 hvalid.2
    · rw [ite_eq_right hvalid]
  · intro b hb z hz
    simpa only [aux,ite_eq_left (And.intro hb hz),mul_zero] using
      Marks.samples_main (M := M) hp hr hrR hL hc hw hx (hu hb hz)
  · intro b hb k _ hk z hz
    have hv := hfit k 0 hk (by omega)
    simp only [Nat.cast_zero,mul_zero,abs_zero,add_zero] at hv
    simpa only [aux,ite_eq_left (And.intro hb hz)] using
      Marks.samples_cross (M := M) hp hr hrR hL hc hw hy (hu hb hz)
        (v := (p:ℤ)*k) (by omega)
  · intro b hb k hk hk' l hl hl'
    have hv : 200*(m:ℤ) + |(p:ℤ)*k| + |4*(p:ℤ)*l| ≤ R :=
      (hfit k l hk' hl').trans (by omega)
    obtain ⟨ρ,g,hρ,hratio,ha,hg,hsample⟩ :=
      ordinary (M := M) hp hR hL hc hgT (by omega) hb hv (hgap b hb k l hk hk' hl hl')
    refine ⟨ρ,g,hρ,hratio,ha,hg,fun z hz => ?_⟩
    simpa only [aux,ite_eq_left (And.intro hb hz)] using hsample z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
