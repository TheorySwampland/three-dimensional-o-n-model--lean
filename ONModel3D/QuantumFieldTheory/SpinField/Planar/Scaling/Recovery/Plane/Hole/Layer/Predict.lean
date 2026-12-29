module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (block data sample)
open scoped Topology ComplexInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Y Z : ι → Region)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) (hd : ∀ᶠ i in U, separated Y Z i)
    {r : ℕ → ℝ} {K s : ℝ} (hs : 0 < s) (hr : Tendsto r (U : Filter ℕ) atTop)
    (hg : ∀ᶠ i in U, room Y Z r K s i)

include hv hd hs hr hg in
theorem predict (a : ℕ → Reading)
    (he : ⟪Ultra.vector V (Reading.waveSeq a),
        Ultra.operator V (joint Y Z univ) (Ultra.vector V (Reading.waveSeq a))⟫ =
      ⟪Ultra.vector V (Reading.waveSeq (fun i => (a i).sq)),
        Ultra.operator V (joint Y Z univ) (Ultra.vector V Wave.state)⟫) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ p : Index in V,
      ∃ g : UniqueCFT.Entropy.Pattern (Patch.total p \ block p.2.2 (holes Y univ p.1)) → ℝ,
        (∀ x, |g x| ≤ 1) ∧
        (∑ x : UniqueCFT.Entropy.Pattern (Patch.total p), UniqueCFT.Entropy.weight (law p) x *
          ((a p.1).wave p x - g (Wave.rest (block p.2.2 (holes Y univ p.1)) x)) ^ 2) ≤ δ := by
  obtain ⟨C,hC⟩ := price_bounded Y Z hs hr hd hg
  have h₁ := Ultra.matrix_element V (joint Y Z univ)
    (Reading.waveSeq (fun i => (a i).sq)) Wave.state
  have h₂ := Ultra.matrix_element V (joint Y Z univ) (Reading.waveSeq a) (Reading.waveSeq a)
  rw [← he] at h₁
  have h := Forecast.limit law (cut Y Z) univ (fun p => (a p.1).wave p)
    (fun p => (a p.1).abs_wave_le_one p) (hC.filter_mono hv) (l := (V : Filter Index))
    (by
      refine h₁.congr fun p => ?_
      change ⟪Project.read (law p) (Patch.total p) ((a p.1).sq.wave p),_⟫ = _
      rw [show (a p.1).sq.wave p = fun x => (a p.1).wave p x ^ 2 from
        funext ((a p.1).wave_sq p)]
      rfl) h₂
  intro δ hδ
  filter_upwards [h.eventually_le_const hδ, (eventually_fits Y Z hd).filter_mono hv]
    with p hp hf
  rw [← cut_union hf univ]
  exact ⟨_,Forecast.forecast_le (law p) (Assembly.fit univ (cut Y Z p).hy)
    ((a p.1).abs_wave_le_one p),hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
