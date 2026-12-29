module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Geometry.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile

/-! The annular table contains every report incident to each active block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Critical MeasureTheory QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open scoped Classical

theorem block_range {s L : ℕ} (hscale : 1000*(Block.width L:ℝ) ≤ (s:ℝ))
    {v x : Site} (hv : v ∈ Block.interior (Block.count L s))
    (hbad : v ∉ box (11*Block.count L s+10)) (hx : x ∈ Block.ball 0 L v 4) :
    10*(s:ℝ) < ‖x‖ ∧ ‖x‖ ≤ 40*(s:ℝ) := by
  let n := Block.count L s
  let w := (Block.width L:ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (Block.width_pos L)
  have hL : (L:ℝ) ≤ w := by
    change (L:ℝ) ≤ (Block.width L:ℝ)
    exact_mod_cast (show L ≤ Block.width L by unfold Block.width; omega)
  obtain ⟨hn,hs,hceil⟩ := Block.count_bounds hscale
  change (n:ℝ)*w ≤ (s:ℝ) at hs
  change (s:ℝ) < ((n:ℝ)+1)*w at hceil
  have hlarge : (1000:ℝ)*w ≤ (n:ℝ)*w := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hw.le
  change v ∈ box (20*n+10) at hv
  rw [mem_box_norm] at hv hbad
  push_cast at hv hbad
  have hv₁ := mul_le_mul_of_nonneg_left hv hw.le
  have hv₂ := mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hw
  have hcenter : ‖Block.center 0 L v‖ = w*‖v‖ := by
    simp only [Block.center,zero_add,w,norm_site_smul (Block.width_pos _)]
  rw [Block.ball,Block.mem_move_box,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hx
  change ‖x-Block.center 0 L v‖ ≤ 4*w+L at hx
  have h₁ := norm_le_norm_sub_add x (Block.center 0 L v)
  have h₂ := norm_le_norm_sub_add (Block.center 0 L v) x
  rw [norm_sub_rev (Block.center 0 L v),hcenter] at h₂
  rw [hcenter] at h₁
  change 1000*w ≤ (s:ℝ) at hscale
  exact ⟨by linarith only [h₂,hx,hL,hv₂,hceil,hlarge,hw],
    by linarith only [h₁,hx,hL,hv₁,hs,hscale,hw]⟩

private theorem active_label {M : ℝ} (hM : 1 ≤ M) {k s L : ℕ}
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hs : 4*(k:ℝ) ≤ (s:ℝ)/M)
    (hscale : 1000*(Block.width L:ℝ) ≤ (s:ℝ))
    {v z : Site} (hv : v ∈ Block.interior (Block.count L s))
    (hbad : v ∉ box (11*Block.count L s+10))
    (hz : Block.touches (net hk D hs) (2*256*s) phase 0 L v (false,z)) :
    z ∈ labels M k := by
  obtain ⟨x,hx,hb⟩ := hz
  have hb' : x ∈ Block.ball 0 L v 4 := by
    rw [Block.ball,Block.mem_move_box] at hb ⊢
    exact hb.trans (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (Block.width L)])
  obtain ⟨hlo,hhi⟩ := block_range hscale hv hbad hb'
  have hp := ((net hk D hs).mem_footprint.mp hx).2
  rw [point_phase] at hp
  let ℓ := (s:ℝ)/M
  let y := (ℓ/k) • Grid.embed z
  change ‖Grid.embed x-y‖ ≤ ℓ/2 at hp
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hk' : 0 < (k:ℝ) := by linarith only [hk]
  have hℓ : ℓ ≤ (s:ℝ) := div_le_self (Nat.cast_nonneg _) hM
  have hℓ' : 0 < ℓ := (by positivity : 0 < 4*(k:ℝ)).trans_le hs
  have hratio : 0 < ℓ/k := div_pos hℓ' hk'
  have h₁ := norm_le_norm_sub_add y (Grid.embed x)
  have h₂ := norm_le_norm_sub_add (Grid.embed x) y
  rw [norm_sub_rev y,Grid.norm_embed] at h₁
  rw [Grid.norm_embed] at h₂
  have hl : 5*(s:ℝ) ≤ ‖y‖ := by linarith only [h₂,hp,hlo,hℓ,Nat.cast_nonneg (α := ℝ) s]
  have hu : ‖y‖ ≤ 50*(s:ℝ) := by linarith only [h₁,hp,hhi,hℓ,Nat.cast_nonneg (α := ℝ) s]
  have he : ‖y‖ = ℓ/k * ‖z‖ := by
    rw [norm_smul,Real.norm_of_nonneg hratio.le,Grid.norm_embed]
  rw [he] at hl hu
  have gain (a : ℝ) : (ℓ/k)*(a*(M*k)) = a*(s:ℝ) := by
    dsimp [ℓ]
    field_simp
  refine mem_labels.mpr ⟨le_of_mul_le_mul_left ?_ hratio,le_of_mul_le_mul_left ?_ hratio⟩
  · rwa [gain]
  · rwa [gain]

/-- Each nonexcluded block reads exactly the incident rows of one fixed global table. -/
theorem display {M : ℝ} (hM : 1 ≤ M) {k s : ℕ} (hk : 4 ≤ (k:ℝ)) (D : ℝ)
    (hs : 4*(k:ℝ) ≤ (s:ℝ)/M) (W : Grid.Window) (ν : Grid.Law)
    {L : ℕ} (hwidth : (s:ℝ)/M ≤ Block.width L) (hscale : 1000*(Block.width L:ℝ) ≤ s) :
    let N := net hk D hs
    let j := label M k
    let n := Block.count L s
    let S := Block.kept N W ν (2*256*s) phase false j Finset.univ
    ∃ A, Block.Display N W ν (2*256*s) phase false j 0 L n (box (11*n+10)) A S := by
  let N := net hk D hs
  let j := label M k
  let A (v : Site) := (Finset.univ : Finset ↥(labels M k)).filter fun i =>
    Block.touches N (2*256*s) phase 0 L v (j i)
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg Prod.snd h)
  have hf (b : Bool) : N.length b ≤ Block.width L := hwidth
  have hn : N.Comparable := by
    intro a b
    change (s:ℝ)/M ≤ 2*((s:ℝ)/M)
    have hp : 0 ≤ (s:ℝ)/M := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hM)
    linarith only [hp]
  refine ⟨A,fun _ => Block.measurable_kept ..,?_,?_,?_,?_⟩
  · intro x u
    rw [Block.kept,ite_eq_left (Finset.mem_univ _)]
    exact Block.local_channel W ν _ N.hk (N.length_four _) (hf _) _ _ _ _ _
  · intro v hv hbad
    refine ⟨hn,hf,?_,hj.injOn,fun _ hu => (Finset.mem_filter.mp hu).2,?_⟩
    · intro x hx
      have hx' := (block_range hscale hv hbad hx).2
      exact mem_box_norm.mpr (by push_cast; linarith only [hx',Nat.cast_nonneg (α := ℝ) s])
    · rintro ⟨b,z⟩ hb hz
      change b = false at hb
      subst b
      let i : ↥(labels M k) := ⟨z,active_label hM hk D hs hscale hv hbad hz⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩
  · intro v _ _ x u hu
    rw [Block.kept,ite_eq_left (Finset.mem_univ _),Block.kept,ite_eq_left hu]
  · intro v _ _ x u hu
    rw [Block.kept,ite_eq_left (Finset.mem_univ _)]
    exact (N.channel_support_level W ν _ phase (j u.1) _ none u.2).mono
      fun y hy hy' => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,hy'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
