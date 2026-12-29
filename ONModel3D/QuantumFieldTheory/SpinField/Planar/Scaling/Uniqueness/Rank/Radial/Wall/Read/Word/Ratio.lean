module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Ratio.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Ratio.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel

/-! # A uniform comparison with the marked lattice dipole

Both orientations use a common separated support. Dividing by the actual
dipole leaves one inverse factor per unmarked leg. Each cell sum cancels
one such factor before the mesh is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical MeasureTheory Filter
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

open NonGaussian.Dipole (corr)

open Equator.Rigid (Measured)

theorem priced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q)
    (hh : 0 < gain Q) (q : Fin m → Bool) {g : Fin m → RealTest} {p : Fin 2 → RealTest}
    (hg : Valid g) (hv : Valid (Fin.append g p)) (hp : ∀ i x, 0 ≤ g i x)
    (W : ℕ → ℕ → Finset Site) :
    ∃ C > (0:ℝ), ∀ j : ℕ, ∀ᶠ i in atTop,
      Priced ν (frame ν S f Q hh h.pos q g W j i)
        (frame ν S f Q hh h.pos ![true,false] p W j i) C := by
  obtain ⟨δ,L,hδ,hL,hgeom⟩ := geometry hv (dimension f Q)
  obtain ⟨A,hA,hrow⟩ := mass hν hS hf hw h hh hg hp W
  obtain ⟨d,_,hd,_,ht⟩ := two hν hS hf hw h hh hδ (add_pos hL hL)
  obtain ⟨D,hD,h₁⟩ := charged hν hS hf hw h hh hδ hL (Fin.append q ![true,false])
  obtain ⟨E,hE,h₂⟩ := charged hν hS hf hw h hh hδ hL (Fin.append q ![false,true])
  have hb' : 0 < (D+E)/(2*d) := by positivity
  refine ⟨A^m * ((D+E)/(2*d)),mul_pos (pow_pos hA _) hb',fun j => ?_⟩
  filter_upwards [hrow j,ht j,h₁ j,h₂ j] with i hi ht' hu hv'
  let a := reciprocal (u i) (h.pos i)
  let s := clock j
  let z := scale ν S f Q hh
  let b := (z a).val * s.val ^ dimension f Q
  have hb : 0 < b := mul_pos (z a).property (Real.rpow_pos_of_pos s.property _)
  refine grid_priced (p := image (dimension f Q) s p) ν q (image (dimension f Q) s g)
    (fun i => (image_window _ _ hg hp i).2) hb' hb hi ?_
  intro y hy
  obtain ⟨⟨hl,hr⟩,hxy⟩ := frame_support g p hgeom y hy
  have hpair : d ≤ b^2 * corr ν (letter ![true,false] (W j i) y) := by
    rw [corr_pair hν]
    exact (ht' _ _ hl hr).1
  refine ⟨pos_of_mul_pos_right (hd.trans_le hpair) (sq_nonneg b),fun x hx => ?_⟩
  obtain ⟨ha,hb'⟩ := hxy x hx
  let w := Fin.append (fun k => (x k).val) (fun k => (y k).val)
  exact scaled_pair ν q (W j i) x y hd hb hpair (hu w ha hb') (hv' w ha hb') hD hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
