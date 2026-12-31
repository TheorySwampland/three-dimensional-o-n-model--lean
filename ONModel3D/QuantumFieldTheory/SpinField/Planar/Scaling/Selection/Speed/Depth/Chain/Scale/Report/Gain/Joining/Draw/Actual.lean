module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Setting

/-! Realize the trial link using the actual corrected joint law, its
full disclosure list and a single independent phase. Both screening and
projection refer to this law with the same prefix radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile

open Finset Reference
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log exp)
open History (Stage Disclosure)
open scoped Classical

variable {A B U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] {m j L₀ : ℕ} {D P κ δ c d : ℝ}
    {p : Letters A} {q : Letters B} {hp : ∀ S y, 0 < entries p S y}
    {hq : ∀ S y, 0 < entries q S y} {K : Word A m → Law U} {b : U → B}
    {H : Word A m → Law B} {l : List (Stage (Word A m × U))}
    {F : ∀ k, Word A k → ℝ} {G : ∀ k, Word B k → ℝ}

theorem linked (hr : Reports hp hq H)
    (hr' : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (hl : Disclosure (b ∘ Prod.snd) l) (hκ : 0 < κ) (hf : Lower p κ)
    (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u) (hc : 0 < c) (hd : 0 < d)
    (hs : ∀ L R : ℕ, ∀ h : 1 ≤ R, 1 ≤ L → L₀ ≤ L → L ≤ R →
      ∀ t (e : Draw.Task l.length R), e.2.val ∈ box (3*R+2*L) →
        Deep (experiment (contain m h) hp K).mass
          ((format (contain m h) l b K (phase j R l.length)).ports j t e)
          e.2.val 0 L (D*(1+(L:ℝ))^3*exp (-(c*L))))
    (ha : ∀ L L' R : ℕ, ∀ h : 1 ≤ R, 1 ≤ L → L₀ ≤ L → L ≤ R →
      Trial.Radius (width m) L' L →
      (format (contain m h) l b K (phase j R l.length)).Presents
        (joint (contain m h) hp K b (θ j R) l (phase j R l.length) F j L L')
        p q F j L L' L (floor A U m κ δ) |log δ| →
      (∀ t (e : Draw.Task l.length R), e.2.val ∈ box (3*R+2*L) →
        Deep (experiment (contain m h) hp K).mass
          ((format (contain m h) l b K (phase j R l.length)).ports j t e)
          e.2.val 0 L (D*(1+(L:ℝ))^3*exp (-(c*L)))) →
      ∃ a C ε : ℝ, (joint (contain m h) hp K b (θ j R) l (phase j R l.length) F j L L').Projected
        q G L a C ε ∧
        C ∈ Set.Icc 0 P ∧ ε ∈ Set.Icc 0 (P*exp (-(d*L)))) :
    Trial.Linked (setting A U m l.length j L₀ D P hκ hδ hc hd) m p F q G := by
  intro L L' R hL hrad hR
  change max 1 L₀ ≤ L at hL
  change 1 * L^4 ≤ R at hR
  have hu := (le_max_left _ _).trans hL
  have hv := (le_max_right _ _).trans hL
  have hw : L ≤ R := (le_self_pow₀ hu (by decide : 4 ≠ 0)).trans (by simpa using hR)
  have h := hu.trans hw
  have ht := ready (contain m h) hp K b (θ j R) l (phase j R l.length) F j L L' hr hr' hl hκ hf hδ hK L
  have he := hs L R h hu hv hw
  obtain ⟨a,C,ε,ha⟩ := ha L L' R h hu hv hw hrad ht he
  refine ⟨Sample A U (8*(2*width m*R)) (8*R),Residue j R,Word A m × U,
    Extra A m (8*R) (8*(2*width m*R)),inferInstance,inferInstance,inferInstance,
    joint (contain m h) hp K b (θ j R) l (phase j R l.length) F j L L',
    format (contain m h) l b K (phase j R l.length),L,a,C,ε,by omega,?_,?_,?_,ha⟩
  · exact (one_mul L).symm.le
  · exact ht.enlarge (le_max_left _ _)
  exact Draw.Tape.guard_of_deep (le_max_right _ _) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile
end
