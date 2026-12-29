module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Vanishing

/-! One common, possibly varying contact for every finite word along
a sequence of physical tables with vanishing force on fixed walls. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Cover
open Discrete.Common (TensorWindow)
open Discrete.Change.Coarse (trajectory)
open Trace (Motion)
open Speed (spacing error)
open Peak.Wall (Template Table)
open scoped Topology

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {k : ℕ}
    {α κ A D ξ σ t₀ K : ℝ} {t : ℕ → ℝ}

theorem sequence (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : 4 ≤ (k:ℝ)) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ)
    {T : Template (Discrete.signal (trajectory ν k hk D α κ A))}
    (hw : Table (trajectory ν k hk D α κ A) T α κ ξ t₀ K) (hσ : 0 < σ)
    (hs : Tendsto t atTop atTop)
    (hv : ∀ u : ℝ, Tendsto
      (fun i => Discrete.signal (trajectory ν k hk D α κ A) (t i+u)) atTop (𝓝 0)) :
    let V := trajectory ν k hk D α κ A
    ∃ c : ℝ × ℕ → ℝ,
      ∀ (i : Separate.Test) (g : ℝ), 0 < g → g ≤ 1 → FixedRadius ν i g →
      ∀ q : Motion, Tendsto (fun z : ℝ × ℕ =>
        let a := spacing (t z.2)
        let M := horizon a (error ξ (t z.2) ^ σ)
        let r := Contact.width ξ (3*σ) (t z.2)
        weighted ν q a (V (t z.2)) (wordRadius a g) M r i +
          c z * contact (boxLaw hν S (t z.2)) q i) (atTop.curry atTop) (𝓝 0) := by
  intro V
  obtain ⟨b,E,c,_,hc⟩ := Hole.physical hν hS hk hp hA ht hw.power hw.unit hσ
  refine ⟨fun z => c z.1 (t z.2),?_⟩
  intro i g hg hg₁ hi q
  obtain ⟨Z,_,hz⟩ := hc i g hg hg₁ hi
  let mass := ∏ j, Contact.size (i.f j)
  let outer := mass * (b.C * E * (64/g) * (b.P*Z)^i.n)
  let inner := mass * (i.n * (9 * (300:ℝ)^3 * (84+72*(1/g)) * (b.B * E * (b.D*Z)^i.n)))
  refine vanishing b.far b.near outer inner (256/g) (262144/g) ?_
  filter_upwards [hz,eventually_gt_atTop (0:ℝ)] with L hL hpos
  obtain ⟨W,_,h⟩ := hL
  let d := mass * b.F * (1+i.n:ℝ)^2 * (64*L)^5 * (b.G*W)^i.n
  have hv' := (Hole.quiet hν hk D hp hA hw hs hv L⁻¹ (inv_pos.mpr hpos)).const_mul d
  rw [mul_zero] at hv'
  refine ⟨_,hv',?_⟩
  filter_upwards [hs.eventually h] with j hj
  refine (hj q).trans_eq ?_
  simp only [Hole.budget,outer,inner,d,mass]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
