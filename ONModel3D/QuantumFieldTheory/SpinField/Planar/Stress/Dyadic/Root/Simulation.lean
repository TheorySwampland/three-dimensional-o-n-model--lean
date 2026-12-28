module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single.Deduced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Joint

/-! A single uniform estimate for separated windows supplies the entire
dyadic root comparison. The power in the logarithmic cutoff is independent
of the choice of the aperture for the angular estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Filter NonGaussian

namespace Nets

variable {ν : Grid.Law} {α κ A K a D q d : ℝ} {k : ℕ}

theorem estimates_of_sector (W : Grid.Window) (he : Function.Even W.value)
    (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ)
    (hk : 4 ≤ (k : ℝ)) (hA : 0 < A) (hsize : κ * A * 3 < 1)
    (ha : 0 < a) (hD : 1 ≤ D) (hq : 0 ≤ q)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hplane : Planes ν α) (hsec : SectorBound ν W k d a D q) :
    Estimates ν W k d (reportScale α κ) A K (a / 2 / 2)
      (jointCoefficient k W (2 * D)) (q + 37) := by
  obtain ⟨ℓ₀,M₀,hsec⟩ := hsec
  have hsched := paired_schedule (A := A) W hp hk hc hplane
  have hready := ready W k hk hp hA hsize (half_pos ha).le
    (show 1 ≤ 2 * D by linarith) hq
  have hdepth := depth_tendsto hp hA
  have hlen : ∀ᶠ n : ℕ in atTop, ℓ₀ ≤ Mesh.length (reportScale α κ) n :=
    hp.length.eventually_ge_atTop _
  filter_upwards [ratio_eventually hp hA (by norm_num : (1:ℝ) < 5/4),
    hlen,hdepth.eventually_ge_atTop 65536, eventually_forall_ge_atTop.mpr
      (hlen.and ((hdepth.eventually_ge_atTop M₀).and (hsched.and hready)))]
    with n hratio hl hn hg m hm _ N hk' hd' hs hr
  obtain ⟨hlm,hM₀,hw,hh⟩ := hg m hm
  obtain ⟨hmod,hprice,hmin,hexp,hcount,hL⟩ := hh N hk' n hs
  have hsch := hw N hk' n hs
  let M := Mesh.depth A (reportScale α κ m)
  let E := D * M ^ q * Real.exp (-(a * M))
  let r := 2 * reportRadius (reportScale α κ) K A m
  have hℓ : ∀ b, ℓ₀ ≤ N.length b := by
    intro b
    cases b
    · rw [hs.coarse]
      exact hl
    · rw [hs.fine]
      exact hlm
  have hsep : SectorAt ν W N.k N.D ℓ₀ M E := by
    rw [hk',hd']
    exact hsec M hM₀
  have hm₁ := hs.one hA.le
  have hd (b) : M / 2 ≤ N.depth b ∧ N.depth b ≤ 4 * M :=
    ⟨(half_le_self (zero_le_one.trans hm₁)).trans (hs.depth_lower hA.le b),
      hs.depth_upper hA.le b⟩
  have hpatch := hsep N rfl rfl hs.comparable hℓ hd r hr
  obtain ⟨hx,hy⟩ := N.both_at W hs hA.le hsep hℓ hn (hratio m hs.adjacent)
  obtain ⟨hE,h₂,hroot⟩ := sector_scale hD ha.le hq hm₁
  have h₀ := N.inputAt_of_sector W hν hs.comparable hr hmin hE h₂ hsch hmod hexp hcount hpatch
  have hr' : 0 < r := by
    have hi : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
    have hj : 0 < N.reach := (Nat.cast_pos (α := ℝ)).mp (by linarith [N.width_four])
    exact (Nat.mul_pos (by decide : 0 < 6) hj).trans_le hr
  have hhf := N.pair_estimates W hν hs hA.le he hr hr' (hsch true) hprice hexp hcount
    (half_pos ha).le (by positivity : 0 ≤ 2 * D) hq hroot hL h₀ hx hy
  simpa only [hk'] using hhf

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
