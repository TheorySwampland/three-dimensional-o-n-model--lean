module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Trim
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Choice

/-! Localize a putative nonzero response in the first slot. Trim the
second slot before choosing the final window in the first slot. This
makes the main term vanish and leaves a uniformly small remainder. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Filter QFTInfra.Foundation

theorem reduce {D : Set (Point 2)} {f g : RealTest} {L : RealTest → RealTest → ℂ}
    (ha : ∀ a b c, L (a+b) c = L a c + L b c)
    (hm : ∀ (t : ℝ) a c, L (t • a) c = (t : ℂ) * L a c)
    (hb : ∀ a b c, L a (b+c) = L a b + L a c)
    (hs : Small D L) (hf : Local.Inside D f) (hg : Local.Inside D g)
    (hz : ∀ p q, Window p → Window q → tsupport ⇑p ⊆ tsupport ⇑f →
      tsupport ⇑q ⊆ tsupport ⇑g → Apart p q → L p q = 0) : L f g = 0 := by
  by_contra hne
  obtain ⟨x, _, p, c, hp, hc, hbound, hsupp⟩ := choose_small (L := fun u => L u g)
    (fun a b _ _ => ha a b g) (fun t _ a _ => hm t a g) hf.1 hne
  obtain ⟨u, s, hrem, heq, hu, hsub, hapart⟩ := trim hg.1 hp
  obtain ⟨n, hn⟩ := (hs hg hrem hc).exists
  obtain ⟨j, hj⟩ := (hapart n).exists
  have he := hz (p j) (u n) (hp.window j) (hu n) (hsupp j) (hsub n) hj
  have hl := hbound j
  rw [heq n, hb, he, zero_add] at hl
  exact hl.not_gt (hn (p j) ⟨hp.window j, (hsupp j).trans hf.2⟩ (hp.1 j).2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
