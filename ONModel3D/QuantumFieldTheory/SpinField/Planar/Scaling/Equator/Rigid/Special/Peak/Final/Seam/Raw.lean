module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Bundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Control a raw change relative to its first partition function, even for signed test products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

theorem raw_jump (hn : G.ν = F.ν)
    (hρ : 0 < F.ρ) (hρ' : 0 < G.ρ) (hf : CompactSource f) (hg : CompactSource g)
    (b₀ : ι → Hole) (I : Finset ι) :
    Source.Expansion.raw G g (bundle b₀ I 1) - Source.Expansion.raw F f (bundle b₀ I 1) = Source.Expansion.raw F f (bundle b₀ I (jump F G f g)) := by
  have hb := bundle_bounded b₀ I
  have h₀ := (hb.mul (Frame.covered_weight hρ hf)).integrable F.ν
  have h₁ := (hb.mul (Frame.covered_weight hρ' hg)).integrable F.ν
  rw [Source.Expansion.raw,Source.Expansion.raw,Source.Expansion.raw,hn,← integral_sub h₁ h₀]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [bundle,Pi.one_apply,jump,Frame.weight,exp_sub,mul_one]
  field_simp

theorem raw_close (hν : IsFreeBoundaryState betaChi F.ν) (hn : G.ν = F.ν)
    (hρ : 0 < F.ρ) (hρ' : 0 < G.ρ) (hf : PositiveSource f H) (hg : PositiveSource g H)
    (ha : Price.Rate K) (h : Packing D U b₀ I) (hu : F.CoversField f U) (hv : G.CoversField g U)
    (hc : Close F.ν i B r (F.site f) (G.site g)) (hp : Pressure.Finite F.ν i (B+4) 4 C) :
    |Source.Expansion.raw G g (bundle b₀ I 1) - Source.Expansion.raw F f (bundle b₀ I 1)| ≤ charge K b₀ I * (r*(4*C)) * F.mass f := by
  rw [raw_jump hn hρ hρ' hf.toCompactSource hg.toCompactSource]
  obtain ⟨hx,hy⟩ := jump_bound hu hv hρ hρ' hf.integrable hg.integrable
  refine Pressure.raw_bound hν hρ hf
    (h.paid ha hc.nonneg (fun z _ hz => hu.site_support hρ z hz) hx hy ?_)
  intro W hw
  have hs := packing h hw
  rw [jump_eq (hu.mono hs) (hv.mono hs) hρ hρ' hf.integrable hg.integrable]
  exact hc.increment hp _

theorem mass_close (hν : IsFreeBoundaryState betaChi F.ν) (hn : G.ν = F.ν)
    (hρ : 0 < F.ρ) (hρ' : 0 < G.ρ) (hf : PositiveSource f H) (hg : PositiveSource g H)
    (ha : Price.Rate K) (hc : Close F.ν i B r (F.site f) (G.site g))
    (hp : Pressure.Finite F.ν i (B+4) 4 C) :
    |G.mass g - F.mass f| ≤ r*(4*C)*F.mass f := by
  obtain ⟨D,hD⟩ := F.covers_compact hf.compact
  obtain ⟨W,hW⟩ := G.covers_compact hg.compact
  have h : Packing (D ∪ W) (D ∪ W) Fin.elim0 (Finset.univ : Finset (Fin 0)) :=
    ⟨Finset.Subset.refl _,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have he := raw_close hν hn hρ hρ' hf hg ha h (hD.mono Finset.subset_union_left)
    (hW.mono Finset.subset_union_right) hc hp
  simpa only [charge,bundle,Finset.univ_eq_empty,Finset.prod_empty,one_mul,
    Pi.one_apply,Source.Expansion.raw,Frame.mass] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
