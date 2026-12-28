module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Net

/-! The physical Taylor errors obey their respective initial-box estimates
at every sufficiently separated pair of lattice and report scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Grid (Marks)
open Scaling


variable {ν : Grid.Law} {k n : ℕ} {h A C : ℝ} {u : Test}

/-- Conditions at a single report scale. -/
structure Scale (n : ℕ) (A h : ℝ) : Prop where
  positive : 0 < n
  spacing : 0 < h
  length : 4 ≤ n * h
  depth : 1 ≤ Mesh.depth A h
  small : 2 * (h * Mesh.depth A h) ≤ 1/4

theorem coarse_scale (hA : 0 ≤ A) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, Scale n A h := by
  have hs := (Coarse.width_tends A).const_mul 2
  rw [mul_zero] at hs
  filter_upwards [Coarse.positive, Coarse.depth_large hA,
    hs.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with t ht hd hb
  have hl : Tendsto (fun n : ℕ => (n:ℝ)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  filter_upwards [eventually_gt_atTop 0, hl.eventually_ge_atTop 4] with m hm hm'
  exact ⟨hm, ht, hm', hd, hb⟩

theorem eventual_scale {f : ℕ → ℝ} (hA : 0 ≤ A)
    (hf : Tendsto f atTop (𝓝[>] (0 : ℝ)))
    (ht : Tendsto (fun n : ℕ => (n:ℝ) * f n) atTop atTop) :
    ∀ᶠ n in atTop, Scale n A (f n) := by
  have hs := (Coarse.width_tends A).const_mul 2
  rw [mul_zero] at hs
  filter_upwards [hf.eventually Coarse.positive, hf.eventually (Coarse.depth_large hA),
    hf.eventually (hs.eventually_le_const (by norm_num : (0:ℝ) < 1/4)),
    eventually_gt_atTop 0, ht.eventually_ge_atTop 4] with n hn hd hb hn' ht'
  exact ⟨hn', hn, ht', hd, hb⟩

theorem Scale.quadratic (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Marks) (hk : 4 ≤ (k : ℝ))
    (hv : Flux.Regular (Flux.field (velocity u.stream)) C) (x : Site) :
    let X := correctionArray ν W H k A u Flux.quadratic h n x
    let r := Grid.Net.reach (n*h) (Mesh.depth A h)
    let B := Local.cost 1 A (price W k 1 (24*C)) 24 h
    Local.Reading ν r X B ∧ Local.Odd r X B := by
  let o := position (mesh n) x
  have hC := hv.pos
  have hh := s.spacing
  have hM := s.depth
  have hc := residual_control hν W H hk s.positive hh s.length hM
    (by positivity : 0 ≤ 24*C) (smooth_quadratic _ o) (hv.quadratic_bound o (by positivity))
  exact ⟨hc.reading, hc.odd (residual_odd hν W H k n h (Mesh.depth A h) o hv.smooth)⟩

theorem Scale.remainder (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Marks) (hk : 4 ≤ (k : ℝ))
    (hv : Flux.Regular (Flux.field (velocity u.stream)) C) (x : Site) :
    let X := correctionArray ν W H k A u Flux.remainder h n x
    let r := Grid.Net.reach (n*h) (Mesh.depth A h)
    let B := Local.cost 2 A (price W k 2 (24*C)) 24 h
    Local.Reading ν r X B ∧ Local.Centered ν r X B := by
  let o := position (mesh n) x
  have hC := hv.pos
  have hh := s.spacing
  have hM := s.depth
  have hc := residual_control hν W H hk s.positive hh s.length hM
    (by positivity : 0 ≤ 24*C) (smooth_remainder hv.smooth o) (hv.remainder_bound o (by positivity))
  exact ⟨hc.reading, hc.centered⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
